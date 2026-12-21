//! A deferred declaration lowers to a maintained definition over a target-realm cell.
//! The ordinary transaction loop takes one coalesced record per source commit. The mirror,
//! maintenance spliced into its writes, and the applied position share one decision.
use super::*;
use crate::ccl::{
    Builtin, StorageKind, TypedBinding,
    site::{Place, PlaceKind, Site},
};
use crate::chl_parser::ast::{AssignTarget, Clause, Materialize, Requirement};

const LABEL: &str = "lower.deferred";

pub(super) fn seed(source: &str) -> Name {
    Name::raw(format!("$seed:{source}"))
}

pub(super) fn cursor(view: &str) -> Name {
    Name::raw(format!("$version:{view}"))
}

/// A duration constructor is recognized by its module's identity, not an import spelling.
/// Its argument uses the usual constant rules, as does a bare nanosecond count.
fn delay_nanos(
    expr: &Spanned<ChlExpr>,
    at: usize,
    ctx: &mut LoweringContext,
) -> Result<u64, LoweringError> {
    use crate::ccl::constant::ConstTerm;
    let refuse = || {
        LoweringError::unsupported(
            expr.span,
            "a deferred delay must be a known nonnegative duration fitting in 64 bits of nanoseconds",
        )
    };
    let (value, scale) = match &expr.node {
        ChlExpr::Call { func, args, .. } if matches!(&func.node, ChlExpr::Qualified(_)) => {
            let ChlExpr::Qualified(q) = &func.node else {
                unreachable!()
            };
            let [arg] = args.as_slice() else {
                return Err(refuse());
            };
            if ctx
                .qualifier_path(&q.qualifier, func.span)?
                .module
                .to_string()
                != "std::time"
            {
                return Err(refuse());
            }
            let scale = match q.name.node.as_str() {
                "nanoseconds" => 1,
                "milliseconds" => 1_000_000,
                "seconds" => 1_000_000_000,
                "minutes" => 60_000_000_000,
                "hours" => 3_600_000_000_000,
                "days" => 86_400_000_000_000,
                _ => return Err(refuse()),
            };
            (arg, scale)
        }
        _ => (expr, 1),
    };
    let term = ctx.const_term(value, at).map_err(|_| refuse())?;
    let ConstTerm::Lit(Lit::Int(n)) = term.inlined().map_err(|_| refuse())? else {
        return Err(refuse());
    };
    n.to_u64()
        .and_then(|n| n.checked_mul(scale))
        .ok_or_else(refuse)
}

pub(super) struct Declaration {
    pub(super) requires: Clause<Requirement>,
    delay: u64,
    option: Rc<NominalDecl>,
    source_domain: Type,
    target_domain: Type,
    span: Span,
}

impl Declaration {
    pub(super) fn new(
        m: &Materialize,
        requires: &Clause<Requirement>,
        ctx: &mut LoweringContext,
    ) -> Result<Self, LoweringError> {
        let mut realm = None;
        let mut delay = None;
        for arg in &m.args {
            let slot = if arg.name.node == "realm" {
                &mut realm
            } else {
                &mut delay
            };
            if slot.replace(&arg.value).is_some() {
                return Err(LoweringError::unsupported(
                    arg.name.span,
                    "a deferred argument is given twice",
                ));
            }
        }
        let Some(delay) = delay else {
            return Err(LoweringError::unsupported(
                m.span,
                "a deferred view requires `delay=`",
            ));
        };
        let delay = delay_nanos(delay, m.span.start, ctx)?;
        let mut requires = requires.clone();
        let [item] = &mut requires.items[..] else {
            return Err(LoweringError::unsupported(
                m.span,
                "a deferred view requires exactly one source transaction",
            ));
        };
        let Requirement::Trait { binder: None, ty } = &mut item.node else {
            return Err(LoweringError::unsupported(
                item.span,
                "a deferred view requires a source transaction",
            ));
        };
        if ty.name != "Transaction" || !ty.qualifier.is_empty() || ty.args.len() > 1 {
            return Err(LoweringError::unsupported(
                item.span,
                "a deferred view requires `Transaction` or `Transaction(R)`",
            ));
        }
        let mut domain = |value: Option<&Spanned<ChlExpr>>| match value {
            None => ctx.default_realm(m.span).map(Type::txn),
            Some(r) => lower_realm(r, ctx).map(Type::txn),
        };
        let source_domain = domain(ty.args.first())?;
        let target_domain = domain(realm)?;
        ty.args = realm.into_iter().cloned().collect();
        Ok(Self {
            requires,
            source_domain,
            target_domain,
            delay,
            span: m.span,
            option: nominal::std_option_decl(m.span, ctx)?,
        })
    }

    pub(super) fn plan(
        self,
        view: &Spanned<SmolStr>,
        function: &mut Expr,
        preceding: &[Spanned<ChlStmt>],
        ctx: &mut LoweringContext,
    ) -> Result<Plan, LoweringError> {
        let names = crate::ccl::ccl_utils::free_names(function);
        let sources = names
            .iter()
            .filter(|n| ctx.is_root_cell(n.base()))
            .collect::<Vec<_>>();
        let [source] = &sources[..] else {
            return Err(LoweringError::unsupported(
                self.span,
                "a deferred view currently needs one directly read map cell",
            ));
        };
        for stmt in preceding.iter().rev() {
            if let ChlStmt::MutAssign {
                target,
                annotation: Some(ann),
                ..
            } = &stmt.node
                && matches!(&target.node,AssignTarget::Name(n) if n.as_str()==source.base())
                && let Some(cell) = cell_annotation_value(&ann.ty, ctx)
            {
                let (value, domain) = cell?;
                if value.holds_type(&|ty| matches!(ty,Type::Nominal(decl,_) if decl.is_reference()))
                {
                    return Err(LoweringError::unsupported(
                        target.span,
                        "a reference cannot cross a deferred source version",
                    ));
                }
                if domain != self.source_domain {
                    return Err(LoweringError::unsupported(
                        self.span,
                        "the transaction of a deferred view must name its source realm",
                    ));
                }
                if crate::ccl::transact_phase::entry_accesses::map_key_type(&value).is_none() {
                    return Err(LoweringError::unsupported(
                        target.span,
                        "a deferred source must be a `Map` cell with data keys",
                    ));
                }
                let mirror = Name::raw(format!("$mirror:{}", view.node));
                let replacement = ctx.tag_machinery(Expr::var(mirror.clone()), self.span, LABEL);
                *function =
                    substitute_param_in_body(std::mem::take(function), source, &replacement, LABEL);
                ctx.deferred_seeds.insert(source.base().to_owned());
                return Ok(Plan {
                    source: (*source).clone(),
                    mirror,
                    value,
                    view: view.node.clone(),
                    module: ctx.places.site(target.span).place.module.clone(),
                    declaration: self,
                });
            }
        }
        Err(LoweringError::unsupported(
            self.span,
            "declare a deferred source cell above its view",
        ))
    }
}

pub(super) struct Plan {
    declaration: Declaration,
    view: SmolStr,
    module: Arc<[SmolStr]>,
    source: Name,
    mirror: Name,
    value: Type,
}

impl Plan {
    fn site(&self, kind: PlaceKind, index: u32) -> Rc<Site> {
        Site::written(Place {
            module: self.module.clone(),
            bindings: Arc::from([self.view.clone()]),
            kind,
            spelling: self.source.base().into(),
            index,
        })
    }

    pub(super) fn declare(self, body: Expr, ctx: &mut LoweringContext) -> Expr {
        let d = &self.declaration;
        let mut bind = |name: Name, ty: Type, init: Expr, body: Expr, index| {
            let init = ctx.tag_machinery_tree(init, d.span, LABEL);
            let decl = Expr::storage_decl(
                StorageKind::Cell,
                name,
                Occurrence::mint(),
                Type::mutable(d.target_domain.clone(), ty),
                init,
                body,
            )
            .declared_at(self.site(PlaceKind::View, index));
            ctx.tag_machinery(decl, d.span, LABEL)
        };
        let body = bind(
            cursor(&self.view),
            d.source_domain.clone(),
            Expr::builtin(Builtin::TxnOrigin).with_ty(d.source_domain.clone()),
            body,
            1,
        );
        bind(
            self.mirror.clone(),
            self.value.clone(),
            Expr::var(seed(self.source.base())),
            body,
            0,
        )
    }

    pub(super) fn maintain(&self, body: Expr, ctx: &mut LoweringContext) -> Expr {
        let d = &self.declaration;
        let at = |var: &str, i| Expr::apply(Expr::var(var), Expr::proj_index(i));
        let row = "$edit";
        let unit = || Expr::lit(Lit::Unit);

        let put = Expr::mut_write_keyed(
            self.mirror.clone(),
            Occurrence::mint(),
            Expr::var("$change:index"),
            Expr::var("$value"),
        );
        let mut place = crate::ccl::place::Place::whole(self.mirror.clone(), Occurrence::mint());
        place
            .path
            .push(crate::ccl::place::Projection::Index(Box::new(Expr::var(
                "$change:index",
            ))));
        let remove = Expr::mut_remove_place(place, unit());
        let loop_ = |var: &str, source: Expr, action: Expr, index| {
            let mut target = TypedBinding::new_unannotated(Name::raw(var), Occurrence::mint());
            target.site = Some(self.site(PlaceKind::For, index));
            Expr::new(TypedExprNode::For {
                position: Box::new(Name::raw(format!("{var}:index"))),
                target,
                iter: Box::new(Expr::apply(source, Expr::builtin(Builtin::Unbox))),
                body: Box::new(Expr::expr_stmt(action, unit())),
            })
        };
        let arm = |ctor: &str, name: &str, empty_payload, action| Branch {
            pattern: Some(crate::ccl::Pattern {
                head: crate::ccl::PatternHead::Constructor {
                    decl: d.option.clone(),
                    ctor: ctor.into(),
                },
                head_occurrence: Occurrence::mint(),
                binding: TypedBinding::new_unannotated(Name::raw(name), Occurrence::mint()),
                empty_payload,
            }),
            guard: Expr::lit(Lit::Bool(true)),
            body: Expr::expr_stmt(action, unit()),
        };
        let apply_change = Expr::match_expr(
            Expr::var("$change"),
            vec![
                arm(crate::ccl::V_SOME.name(), "$value", false, put),
                arm(crate::ccl::V_NONE.name(), "$none", true, remove),
            ],
        );
        let advance = Expr::mut_write(cursor(&self.view), Occurrence::mint(), at(row, 0));
        let chain = Expr::expr_stmt(
            loop_("$change", at(row, 1), apply_change, 1),
            Expr::expr_stmt(advance, unit()),
        );
        let history = Expr::apply(
            Expr::var(self.source.clone()),
            Expr::builtin(Builtin::EditHistory(d.delay, d.option.clone())),
        );
        let apply = Expr::begin(d.target_domain.clone(), chain);
        let stream = loop_(row, history, apply, 0);
        let stream = ctx.tag_machinery_tree(stream, d.span, LABEL);
        ctx.tag_machinery(Expr::expr_stmt(stream, body), d.span, LABEL)
    }
}
