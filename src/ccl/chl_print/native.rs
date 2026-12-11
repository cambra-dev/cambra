//! Notation for the native judgments of a quantified type. The printer reads declarations
//! and premises, not the state of a solver that has instantiated them.
use super::Printer;
use crate::ccl::capabilities::{
    Capabilities, Capability, CapabilityPremise, CapabilitySet, CapabilityVar, CapabilityVarId,
    Effect, Filter, Repr, Requirement,
};
use crate::ccl::subst::{Elim, JoinSite, Mapping, Subst, WitnessMapping};
use crate::ccl::ty::{
    FunKind, FunKindVar, FunKindVarId, PolyType, TraitRequirement, TypeKind, TypeParam,
    TypeParamId, WitnessId,
};
use crate::ccl::{Name, Type};
use std::collections::HashMap;

#[derive(Default)]
pub(super) struct NativeNames {
    scopes: Vec<Declarations>,
    witnesses: HashMap<WitnessId, usize>,
}

struct Declarations {
    types: HashMap<TypeParamId, String>,
    kinds: Vec<FunKindVarId>,
    capabilities: Vec<CapabilityVarId>,
    orderings: Vec<u32>,
}

impl NativeNames {
    pub(super) fn active(&self) -> bool {
        !self.scopes.is_empty()
    }

    fn enter(&mut self, poly: &PolyType) {
        let mut associated = HashMap::new();
        for (index, requirement) in poly.requires.iter().enumerate() {
            for (member, ty) in &requirement.assoc {
                if let Some((param, _)) = ty.applied_parameter()
                    && poly.is_member(param)
                {
                    associated
                        .entry(param.id)
                        .or_insert_with(|| format!("r{}::{member}", index + 1));
                }
            }
        }
        let mut types = HashMap::new();
        for p in &poly.params {
            let stem = associated
                .get(&p.param.id)
                .map_or(p.param.spelling.as_str(), String::as_str);
            let name = std::iter::once(stem.to_string())
                .chain((1..).map(|i| format!("{stem}_{i}")))
                .find(|name| {
                    !types.values().any(|n| n == name)
                        && !self
                            .scopes
                            .iter()
                            .any(|scope| scope.types.values().any(|n| n == name))
                })
                .expect("finite declarations have a distinct spelling");
            types.insert(p.param.id, name);
        }
        self.scopes.push(Declarations {
            types,
            kinds: poly
                .function_kinds
                .parameters
                .iter()
                .map(|k| k.uid)
                .collect(),
            capabilities: poly
                .capability_scheme
                .parameters
                .iter()
                .map(|v| v.uid)
                .collect(),
            orderings: poly
                .ordering_declarations()
                .into_iter()
                .map(|r| r.ordering().unwrap().id)
                .collect(),
        });
    }

    pub(super) fn parameter(&self, p: &TypeParam) -> String {
        self.parameter_id(p.id)
            .unwrap_or_else(|| p.spelling.to_string())
    }

    fn parameter_id(&self, id: TypeParamId) -> Option<String> {
        self.scopes
            .iter()
            .rev()
            .find_map(|scope| scope.types.get(&id).cloned())
    }

    fn name<T: Eq>(
        &self,
        id: T,
        stem: &str,
        declarations: impl Fn(&Declarations) -> &[T],
    ) -> Option<String> {
        let mut offset = 0;
        for scope in &self.scopes {
            let local = declarations(scope);
            if let Some(i) = local.iter().position(|v| *v == id) {
                return Some(format!("{stem}{}", offset + i + 1));
            }
            offset += local.len();
        }
        None
    }

    pub(super) fn kind(&self, k: &FunKindVar) -> String {
        self.name(k.uid, "κ", |s| &s.kinds)
            .unwrap_or_else(|| format!("free({k:?})"))
    }

    fn capability(&self, v: &CapabilityVar) -> String {
        self.name(v.uid, "ε", |s| &s.capabilities)
            .unwrap_or_else(|| format!("free({v:?})"))
    }

    fn ordering(&self, id: u32) -> String {
        self.name(id, "ω", |s| &s.orderings)
            .unwrap_or_else(|| format!("free(ω{id})"))
    }

    pub(super) fn witness(&mut self, id: WitnessId) -> String {
        let next = self.witnesses.len() + 1;
        format!("w{}", self.witnesses.entry(id).or_insert(next))
    }
}

fn comma(items: impl IntoIterator<Item = String>) -> String {
    items.into_iter().collect::<Vec<_>>().join(", ")
}

impl Printer<'_, '_> {
    pub(super) fn native_poly(&mut self, poly: &PolyType) -> String {
        self.native.enter(poly);
        let mut declarations = Vec::new();
        let mut premises = Vec::new();
        for p in &poly.params {
            let name = self.native.parameter(&p.param);
            let index_names = p.param.index_names();
            let kind = match p.kind.family_domains() {
                Some(domains) if !index_names.is_empty() => self
                    .with_native_binders(index_names.iter().zip(domains), |printer, shown| {
                        printer.native_family_kind(shown, p.kind.family_bound())
                    }),
                _ => self.native_type_kind(&p.kind),
            };
            declarations.push(format!("{name}: {kind}"));
            for (lower, _) in &p.lower {
                premises.push(format!("{} <: {name}", self.ty(lower)));
            }
            for (upper, _) in &p.upper {
                premises.push(format!("{name} <: {}", self.ty(upper)));
            }
            if !p.param.clause_except.is_empty() {
                premises.push(format!(
                    "{name} excludes {}",
                    self.native_items(p.param.clause_except.iter())
                ));
            }
        }
        let kinds = &poly.function_kinds;
        let term_types: HashMap<_, _> = kinds
            .term_binders
            .iter()
            .map(|(name, ty)| (name, self.ty(ty)))
            .collect();
        for k in &kinds.parameters {
            let name = self.native.kind(k);
            let pin = k.quantified_pin();
            let binders = k.named_binder_ids(&crate::ccl::infer::solver::Closed::default());
            let witnesses = comma(binders.into_iter().map(|w| self.native.witness(w)));
            let scope = comma(k.telescope.iter().map(|name| match term_types.get(name) {
                Some(ty) => format!("{name}: {ty}"),
                None => name.to_string(),
            }));
            declarations.push(format!(
                "{name}: FunctionKind({pin:?}) at [{scope}] witnesses [{witnesses}]"
            ));
            if let Some(owner) = k.binders_of() {
                premises.push(format!(
                    "binders({name}) = binders({})",
                    self.native.kind(owner)
                ));
            }
        }
        let caps = &poly.capability_scheme;
        for c in &caps.parameters {
            declarations.push(format!(
                "{}: Capabilities at [{}]",
                self.native.capability(c),
                self.native_scope(&c.telescope)
            ));
        }
        let family_indices: HashMap<_, _> = poly
            .params
            .iter()
            .map(|p| (p.param.id, p.param.index_names()))
            .collect();
        for b in &kinds.bindings {
            let param = self
                .native
                .parameter_id(b.parameter)
                .unwrap_or_else(|| format!("free({:?})", b.parameter));
            let indices = comma(
                family_indices
                    .get(&b.parameter)
                    .into_iter()
                    .flat_map(|names| names.iter())
                    .map(ToString::to_string),
            );
            let scopes = comma(b.witness_scopes.iter().map(|s| {
                use crate::ccl::infer_var::WitnessScope;
                match s {
                    WitnessScope::Kind(k) => format!("binders({})", self.native.kind(k)),
                    WitnessScope::Binders(ws) => {
                        format!("[{}]", comma(ws.iter().map(|w| self.native.witness(*w))))
                    }
                }
            }));
            premises.push(format!(
                "kind({param}[{indices}]) = {} under [{scopes}]",
                self.native.kind(&b.kind)
            ));
        }
        for b in &kinds.bounds {
            let owner = self.native.kind(&b.owner);
            let other = self.native_fun_kind(&b.other);
            let (lower, upper) = if b.lower {
                (other, owner)
            } else {
                (owner, other)
            };
            let frame = if b.frame.is_id() {
                String::new()
            } else {
                format!(" under {}", self.native_substitution(&b.frame))
            };
            premises.push(format!("{lower} <:kind {upper}{frame}"));
        }
        let scoped_body = match &poly.body {
            Type::Fun {
                binder,
                fun_kind,
                domain,
                codomain,
                capabilities,
            } if poly.requirements_read_argument() => {
                let suffix = self.native_capability_suffix(capabilities);
                let (text, crossing) = self.fun(
                    binder,
                    fun_kind,
                    domain,
                    codomain,
                    capabilities,
                    super::FollowingClauses::ReadArguments,
                );
                Some((format!("{text}{suffix}"), crossing))
            }
            _ => None,
        };
        for (i, r) in poly.requires.iter().enumerate() {
            let premise = if let Some((_, crossing)) = &scoped_body {
                self.binders.push(crossing.clone());
                let text = self.native_trait(r);
                self.binders.pop();
                text
            } else {
                self.native_trait(r)
            };
            premises.push(format!("r{}: {premise}", i + 1));
        }
        for check in &poly.result_barriers {
            let result = self
                .native
                .parameter_id(check.parameter)
                .expect("a checked result is declared");
            let private = comma(check.private.iter().map(ToString::to_string));
            premises.push(format!("check result {result} under [{private}]"));
        }
        for r in &poly.subtypes {
            let relation = if r.defines_family { "=" } else { "<:" };
            let context = r.context.as_deref();
            let binders = context.map_or(&[][..], |ctx| ctx.binders.as_slice());
            premises.push(self.native_quantifier(binders, |printer| {
                let mut premise = format!(
                    "{} {relation} {}",
                    printer.ty(&r.lower),
                    printer.ty(&r.upper)
                );
                if let Some(context) = context {
                    if !context.lexical.is_empty() {
                        let definitions = comma(context.lexical.iter().map(|(name, term)| {
                            format!(
                                "{} = {}",
                                printer.native_term_name(name),
                                printer.native_argument(term)
                            )
                        }));
                        premise.push_str(&format!(" with [{definitions}]"));
                    }
                    if !context.lower.is_id() || !context.upper.is_id() {
                        premise.push_str(&format!(
                            " under ({}, {})",
                            printer.native_substitution(&context.lower),
                            printer.native_substitution(&context.upper)
                        ));
                    }
                    if let Some(guard) = &context.guard {
                        premise.push_str(&format!(" when {}", printer.ty(guard)));
                    }
                }
                premise
            }));
        }
        for r in &poly.memberships {
            premises.push(self.native_quantifier(&r.binders, |printer| {
                format!(
                    "{} : {}",
                    printer.ty(&r.ty),
                    printer.native_type_kind(&r.kind)
                )
            }));
        }
        for r in poly.ordering_declarations() {
            let order = r.ordering().unwrap();
            premises.push(format!(
                "{} := {}",
                self.native.ordering(order.id),
                self.native_requirement(r)
            ));
        }
        for p in &caps.premises {
            premises.push(self.native_capability_premise(
                poly,
                p,
                scoped_body.as_ref().map(|(_, scope)| scope),
            ));
        }
        let body = scoped_body.map_or_else(|| self.ty(&poly.body), |(text, _)| text);
        self.native.scopes.pop();
        // The explicit native clauses are not a source annotation. In particular, no
        // unexpressible constraint is omitted to manufacture a CHL type.
        format!(
            "forall ({}) {body} where [{}]",
            declarations.join(", "),
            premises.join("; ")
        )
    }

    /// Render a named telescope where later domains and its body can read
    /// the names introduced by earlier entries.
    fn with_native_binders<'a, R>(
        &mut self,
        binders: impl IntoIterator<Item = (&'a Name, &'a Type)>,
        render: impl FnOnce(&mut Self, String) -> R,
    ) -> R {
        let depth = self.spelled.len();
        let mut shown = Vec::new();
        for (name, ty) in binders {
            let preferred = super::spelling(name);
            let spelled = self.fresh(preferred.as_deref().unwrap_or("x"));
            shown.push(format!("{spelled}: {}", self.ty(ty)));
            self.spelled.push((name.clone(), spelled));
        }
        let result = render(self, shown.join(", "));
        self.spelled.truncate(depth);
        result
    }

    fn native_quantifier(
        &mut self,
        binders: &[(Name, Type)],
        render: impl FnOnce(&mut Self) -> String,
    ) -> String {
        if binders.is_empty() {
            return render(self);
        }
        self.with_native_binders(
            binders.iter().map(|(name, ty)| (name, ty)),
            |printer, shown| format!("forall ({shown}) {}", render(printer)),
        )
    }

    fn native_term_name(&self, name: &Name) -> String {
        self.spelled
            .iter()
            .rev()
            .find(|(binder, _)| binder == name)
            .map_or_else(|| name.to_string(), |(_, spelled)| spelled.clone())
    }

    fn native_scope(&self, scope: &crate::ccl::infer_var::Telescope) -> String {
        comma(scope.iter().map(|name| self.native_term_name(name)))
    }

    fn native_substitution(&mut self, subst: &Subst) -> String {
        let (binders, witnesses, eliminations) = subst.parts();
        let mut entries = Vec::new();
        for (name, mapping) in binders {
            let name = self.native_term_name(name);
            entries.push(match mapping {
                Mapping::Rename(to) => format!("rename {name} to {}", self.native_term_name(to)),
                Mapping::Discharge(term) => {
                    format!("substitute {name} = {}", self.native_argument(term))
                }
                Mapping::Let(term) => format!("let {name} = {}", self.native_argument(term)),
                Mapping::Join(term, site) => {
                    let site = match site {
                        JoinSite::Contribution => "contribution",
                        JoinSite::Arm => "arm",
                    };
                    let key = term
                        .as_ref()
                        .map(|term| format!(" at {}", self.native_argument(term)))
                        .unwrap_or_default();
                    format!("join {name} from {site}{key}")
                }
            });
        }
        for (&witness, mapping) in witnesses {
            entries.push(self.native_witness_mapping(witness, mapping));
        }
        for operation in eliminations {
            entries.push(match operation {
                Elim::Top(term) => format!("project witnesses of {}", self.native_argument(term)),
                Elim::Kind(k, term) => format!(
                    "project {} witnesses of {}",
                    self.native.kind(k),
                    self.native_argument(term)
                ),
                Elim::ReadBack(k, term) => format!(
                    "read {} witnesses of {} as binders",
                    self.native.kind(k),
                    self.native_argument(term)
                ),
                Elim::Onto(k) => format!("use binders({})", self.native.kind(k)),
                Elim::Map(mappings) => format!(
                    "then [{}]",
                    comma(
                        mappings
                            .iter()
                            .map(|(&w, m)| self.native_witness_mapping(w, m))
                    )
                ),
            });
        }
        format!("[{}]", entries.join(", "))
    }

    fn native_witness_mapping(&mut self, witness: WitnessId, mapping: &WitnessMapping) -> String {
        let name = self.native.witness(witness);
        match mapping {
            WitnessMapping::Rename(to) => format!("rename {name} to {}", self.native.witness(*to)),
            WitnessMapping::Discharge(ty) => format!("substitute {name} = {}", self.ty(ty)),
        }
    }

    fn native_argument(&mut self, term: &crate::ccl::Expr) -> String {
        format!(
            "({}: {})",
            self.expr(term, super::Prec::And, &Vec::new()),
            self.ty(&term.ty)
        )
    }

    pub(super) fn native_type_kind(&mut self, k: &TypeKind) -> String {
        match k {
            TypeKind::Enumerated(ts) => format!("[{}]", comma(ts.iter().map(|t| self.ty(t)))),
            TypeKind::SubtypesOf(t) => format!("SubtypesOf({})", self.ty(t)),
            TypeKind::UIntRanges => "UIntRanges".into(),
            TypeKind::Type => "Type".into(),
            TypeKind::Family { .. } => {
                let domains = comma(k.family_domains().unwrap().iter().map(|d| self.ty(d)));
                self.native_family_kind(domains, k.family_bound())
            }
        }
    }

    fn native_family_kind(&mut self, domains: String, bound: Option<&Type>) -> String {
        let values = bound.map_or_else(
            || "Type".to_string(),
            |ty| format!("SubtypesOf({})", self.ty(ty)),
        );
        format!("({domains}) => {values}")
    }

    fn native_fun_kind(&mut self, k: &FunKind) -> String {
        match k {
            FunKind::Var(k) => self.native.kind(k),
            FunKind::Compute => "Compute".into(),
            FunKind::Data(None) => "Plain".into(),
            FunKind::Data(Some(ws)) => format!(
                "Sum({})",
                comma(ws.iter().map(|w| {
                    let name = self.native.witness(*w.id());
                    format!("{name}: {}", self.native_type_kind(&w.type_kind()))
                }))
            ),
        }
    }

    fn native_trait(&mut self, r: &TraitRequirement) -> String {
        self.native_quantifier(&r.binders, |printer| printer.native_trait_body(r))
    }

    fn native_trait_body(&mut self, r: &TraitRequirement) -> String {
        let mut args: Vec<_> = r.args.iter().map(|ty| self.ty(ty)).collect();
        args.extend(r.terms.iter().map(|name| self.native_term_name(name)));
        let mut members = Vec::new();
        for (name, t) in &r.assoc {
            members.push(format!("{name} <: {}", self.ty(t)));
        }
        for (id, c) in &r.effect_assoc {
            let member = r
                .trait_
                .effect_assocs
                .iter()
                .find(|p| p.param.id == *id)
                .map_or_else(|| format!("{id:?}"), |p| p.param.spelling.to_string());
            members.push(format!(
                "{member} = {}",
                self.native_item(&Capability::Param(c.clone()))
            ));
        }
        if let Some(output) = &r.output_refinement {
            let operands = comma(
                output
                    .operands
                    .iter()
                    .map(|term| self.expr(term, super::Prec::And, &Vec::new())),
            );
            members.push(format!(
                "{} refined by {:?}({operands})",
                output.assoc, output.template
            ));
        }
        format!(
            "{}({}){}",
            r.trait_,
            args.join(", "),
            if members.is_empty() {
                String::new()
            } else {
                format!(" with [{}]", members.join(", "))
            }
        )
    }

    fn native_requirement(&mut self, r: &Requirement) -> String {
        if let Some(order) = r.ordering() {
            let name = self.native.ordering(order.id);
            let (positions, caps) = if let Type::Family { binders, body } = &order.positions {
                let (binders, (body, caps)) = self.with_family_binders(binders, |printer| {
                    let capabilities = printer.clause_keys_in(&order.capabilities, None);
                    (printer.ty(body), printer.native_capabilities(&capabilities))
                });
                (format!("\\{} -> {body}", binders.join(", ")), caps)
            } else {
                (
                    self.ty(&order.positions),
                    self.native_capabilities(&order.capabilities),
                )
            };
            let iter = order
                .iter
                .as_ref()
                .map(|t| format!(", iter={}", self.ty(t)))
                .unwrap_or_default();
            let assumptions = comma(order.assumptions.iter().map(|r| self.native_trait(r)));
            return format!(
                "{name}: OrderableIfRequiredBy({positions}, {caps}{iter}) under [{assumptions}]"
            );
        }
        self.native_trait(r.requirement())
    }

    fn native_item(&mut self, item: &Capability) -> String {
        match item {
            Capability::Requires(r) => self.native_requirement(r),
            Capability::Causes(Effect::Raise(r)) => format!("Raise({})", self.ty(&r.ty)),
            Capability::Causes(e) => e.to_string(),
            Capability::Every(e) => format!("{}{}", e.head(), self.native_except(e.except.iter())),
            Capability::Param(p) => {
                let catches = p
                    .catches
                    .as_ref()
                    .map(|c| c.render_native(|t| self.ty(t)))
                    .unwrap_or_default();
                format!(
                    "{}{}{catches}",
                    p.applied_name(&self.native.parameter(&p.param)),
                    self.native_except(p.except.iter())
                )
            }
        }
    }

    fn native_items<'a>(&mut self, items: impl IntoIterator<Item = &'a Capability>) -> String {
        comma(items.into_iter().map(|i| self.native_item(i)))
    }

    fn native_except<'a>(&mut self, items: impl IntoIterator<Item = &'a Capability>) -> String {
        let text = self.native_items(items);
        if text.is_empty() {
            text
        } else {
            format!(" except {{{text}}}")
        }
    }

    fn native_set(&mut self, s: &CapabilitySet) -> String {
        let mut items = s.items().map(|i| self.native_item(&i)).collect::<Vec<_>>();
        for source in s.vars.values() {
            let at = if source.at_position {
                "position"
            } else {
                "source"
            };
            items.push(format!("{at}({})", self.native.capability(&source.var)));
        }
        format!("{{{}}}", items.join(", "))
    }

    fn native_capabilities(&mut self, caps: &Capabilities) -> String {
        match caps.repr() {
            Repr::Var(v) => self.native.capability(v),
            Repr::Split { accepted, provided } => format!(
                "in {} out {}",
                self.native.capability(accepted),
                self.native.capability(provided)
            ),
            Repr::Clause(w) => format!(
                "{}{}",
                self.native_set(&w.set),
                match (w.open_requires, w.open_causes) {
                    (false, false) => "",
                    (true, false) => " open requirements",
                    (false, true) => " open effects",
                    (true, true) => " open requirements and effects",
                }
            ),
            Repr::Children(c) => {
                let (parts, supplies_transaction) = c.structure();
                let text = comma(parts.map(|(part, catches)| {
                    let part = self.native_capabilities(part);
                    if let Some(catches) = catches {
                        format!(
                            "{part} catch [{}]",
                            comma(catches.iter().map(|t| self.ty(t)))
                        )
                    } else {
                        part
                    }
                }));
                format!(
                    "union({text}){}",
                    if supplies_transaction {
                        " supplying Transaction"
                    } else {
                        ""
                    }
                )
            }
        }
    }

    pub(super) fn native_capability_suffix(&mut self, caps: &Capabilities) -> String {
        if caps.known_set().is_some_and(CapabilitySet::is_empty) {
            String::new()
        } else {
            format!(" capabilities {}", self.native_capabilities(caps))
        }
    }

    fn native_filter(&mut self, f: &Filter) -> String {
        let mut filters = Vec::new();
        if let Some(causes) = f.of_causes {
            filters.push(if causes { "effects" } else { "requirements" }.into());
        }
        if let Some(kind) = &f.when_data {
            filters.push(format!("when {} is Data", self.native.kind(kind)));
        }
        if !f.discharges.is_empty() {
            filters.push(format!(
                "discharge [{}]",
                comma(f.discharges.iter().map(|r| self.native_requirement(r)))
            ));
        }
        if !f.stated.is_empty() {
            filters.push(format!(
                "subtract stated [{}]",
                self.native_items(&f.stated)
            ));
        }
        if !f.except.is_empty() {
            filters.push(format!("except [{}]", self.native_items(&f.except)));
        }
        if let Some(catch) = &f.catches {
            filters.push(format!(
                "catch [{}]",
                comma(catch.clauses().iter().map(|t| self.ty(t)))
            ));
        }
        if filters.is_empty() {
            String::new()
        } else {
            format!(" through [{}]", filters.join("; "))
        }
    }

    fn native_capability_premise(
        &mut self,
        poly: &PolyType,
        p: &CapabilityPremise,
        scope: Option<&super::Crossing>,
    ) -> String {
        match p {
            CapabilityPremise::Catchable { input, catch } => {
                let input = if let Some(v) = input.provided_var() {
                    self.native.capability(v)
                } else {
                    CapabilityPremise::catchable_parameter(&self.clause_keys_in(input, scope))
                        .expect("catch bound input")
                        .name_with_arguments()
                };
                let clauses: Vec<_> = catch.clauses().iter().map(|t| self.component(t)).collect();
                format!("{input} <: CatchableBy({})", clauses.join(", "))
            }
            CapabilityPremise::Contains { owner, value } => format!(
                "{} contains {}",
                self.native.capability(owner),
                self.native_item(&value.item)
            ),
            CapabilityPremise::Within { owner, upper } => {
                let direction = match (upper.of_requires, upper.of_causes) {
                    (true, true) => "all",
                    (true, false) => "requirements",
                    (false, true) => "effects",
                    (false, false) => "neither direction",
                };
                let forbidden = comma(
                    upper
                        .forbidden
                        .iter()
                        .map(|e| self.native_item(&Capability::Causes(e.clone()))),
                );
                format!(
                    "{} within {} for {direction} forbidden [{forbidden}]",
                    self.native.capability(owner),
                    self.native_capabilities(&upper.allowed)
                )
            }
            CapabilityPremise::Flows(f) => format!(
                "{} flows to {}{}",
                self.native.capability(&f.source),
                self.native.capability(&f.target),
                self.native_filter(&f.filter)
            ),
            CapabilityPremise::OpenInput(v) => format!("open input({})", self.native.capability(v)),
            CapabilityPremise::Defined { owner, of_causes } => format!(
                "defined {}({})",
                if *of_causes {
                    "effects"
                } else {
                    "requirements"
                },
                self.native.capability(owner)
            ),
            CapabilityPremise::InputProxy { source, proxy } => format!(
                "input proxy({}, {})",
                self.native.capability(source),
                self.native.capability(proxy)
            ),
            CapabilityPremise::TraitEffect {
                owner,
                premise,
                assoc,
            } => {
                let member = poly.requires[*premise]
                    .trait_
                    .effect_assocs
                    .iter()
                    .find(|p| p.param.id == *assoc)
                    .expect("associated effect of the premise");
                format!(
                    "r{}::{} flows to {}",
                    premise + 1,
                    member.param.spelling,
                    self.native.capability(owner)
                )
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::capabilities::{Blame, LocatedCapability};
    use crate::ccl::infer::solver::{PolyScheme, Solver};
    use crate::ccl::infer_var::Telescope;
    use crate::ccl::{BaseType, Type};
    use std::rc::Rc;

    #[test]
    fn a_native_contract_binds_collection_names_in_dependent_domains_and_frames() {
        use crate::ccl::Expr;
        use crate::ccl::ty::{
            CollectionProjection, HeldTerm, PolyParam, SubtypeContext, SubtypeRequirement,
        };

        let collection = Name::anf_temp();
        let key = Name::iter_record();
        let int = Type::Base(BaseType::Int);
        let array = Type::data_fun(Type::UIntRange(2), int.clone());
        let source = HeldTerm::new(Expr::var(collection.clone()).with_ty(array.clone()));
        let keys = Type::CollectionProjection(CollectionProjection::keys(Rc::clone(&source)));
        let family =
            TypeParam::declared_family("V", 2).with_index_names([collection.clone(), key.clone()]);
        let mut declaration = PolyParam::with_bound(family, None, None);
        declaration.kind = TypeKind::family(vec![array.clone(), keys.clone()], None);

        let mut comparison = SubtypeRequirement::new(keys.clone(), int.clone());
        comparison.context = Some(Box::new(SubtypeContext {
            lexical: Vec::new(),
            binders: vec![(collection, array), (key, keys)],
            lower: Subst::eliminating(source),
            upper: Subst::id(),
            guard: None,
        }));
        let scheme = Type::Poly(Rc::new(PolyType {
            params: vec![declaration],
            subtypes: vec![comparison],
            body: int,
            requires: Vec::new(),
            memberships: Vec::new(),
            result_barriers: Vec::new(),
            function_kinds: Default::default(),
            capability_scheme: Default::default(),
        }));
        let text = crate::ccl::chl_print::chl_type(&scheme);
        assert!(
            text.contains("V: (x: Array(2, Int), x1: Keys(x))"),
            "{text}"
        );
        assert!(
            text.contains("forall (x: Array(2, Int), x1: Keys(x)) Keys(x) <: Int"),
            "{text}"
        );
        assert!(
            text.contains("project witnesses of (x: Array(2, Int))"),
            "{text}"
        );
    }

    #[test]
    fn a_native_contract_prints_its_detached_declarations_and_constraints() {
        let make = || {
            let solver = &mut Solver::new();
            let scope = Telescope::empty();
            let accepted = CapabilityVar::fresh(solver, 1, &scope);
            let provided = CapabilityVar::fresh(solver, 1, &scope);
            let source = CapabilityVar::fresh(solver, 1, &scope);
            provided.record(
                solver,
                LocatedCapability {
                    item: Capability::Causes(Effect::AffectWorld),
                    at: None,
                },
            );
            provided.flows_from(
                solver,
                &source,
                Filter {
                    of_causes: Some(true),
                    ..Default::default()
                },
            );
            provided.define_direction(solver, true);
            accepted.bound_above(
                solver,
                crate::ccl::capabilities::Upper {
                    allowed: Capabilities::var(Rc::clone(&provided)),
                    of_requires: false,
                    of_causes: true,
                    forbidden: Default::default(),
                    blame: Blame::Signature(None),
                },
            );
            let int = Type::Base(BaseType::Int);
            let body = Type::fun(int.clone(), int)
                .with_capabilities(Capabilities::split(accepted, provided));
            PolyScheme::poly(0, body).generalize(solver).polymorphic
        };
        // The originating solver has gone away before either rendering.
        let a = Type::Poly(make());
        let b = Type::Poly(make());
        let text = crate::ccl::chl_print::chl_type(&a);
        assert_eq!(text, crate::ccl::chl_print::chl_type(&b));
        assert!(text.contains("capabilities in ε1 out ε2"), "{text}");
        assert!(text.contains("ε1 within ε2 for effects"), "{text}");
        assert!(text.contains("ε3 flows to ε2 through [effects]"), "{text}");
        assert!(text.contains("defined effects(ε2)"), "{text}");
        assert!(text.contains("ε2 contains AffectWorld"), "{text}");
        assert_eq!(a.to_string(), text);
    }
}
