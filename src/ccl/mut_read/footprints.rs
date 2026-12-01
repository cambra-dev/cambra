//! Logical access paths through the immutable snapshots named by ANF and mut_read.
//!
//! A snapshot can feed several projections. Its storage read requires their union,
//! or the whole value if any use consumes it whole. The analysis does not change
//! the snapshot binding, its type, or its evaluation position.

use std::collections::HashMap;

use crate::ccl::{
    Builtin, Expr, Lit, Name, ProjKey, Type, TypedExprNode,
    mut_scope::{self, Muts},
    place::{Footprint, FootprintStep, ParameterMode, product_field},
    provenance::NodeId,
};

/// The access paths of each mutable reference, before types settle whether an
/// application of the snapshot is a data lookup or a call of a stored function.
#[derive(Default)]
pub(crate) struct ReadFootprints {
    paths: HashMap<NodeId, Vec<Origin>>,
}

#[derive(Clone, Debug)]
struct Origin {
    mention: NodeId,
    root: Name,
    path: Vec<Step>,
}

#[derive(Clone, Debug)]
enum Step {
    Field(ProjKey),
    /// A checked lookup is a collection operation by construction.
    Checked(Option<Lit>),
    /// An ordinary application is a lookup only if its function is a collection.
    Apply(Option<Lit>),
}

struct Alias {
    origin: Origin,
    used: bool,
}

struct Walk {
    muts: Muts,
    aliases: HashMap<Name, Alias>,
    reads: ReadFootprints,
}

impl ReadFootprints {
    pub(crate) fn collect(expr: &Expr) -> Self {
        let muts = mut_scope::bound_in(expr);
        if muts.is_empty() {
            return Self::default();
        }
        let mut walk = Walk {
            muts,
            aliases: HashMap::new(),
            reads: Self::default(),
        };
        walk.consume(expr);
        walk.reads
    }

    /// The regions a read names. An unresolved function kind or missing shape
    /// cannot establish that an application selects an entry, so it retains the
    /// enclosing region. A missing analysis entry means a whole read.
    pub(crate) fn regions(&self, mention: NodeId, root: &Name, content: &Type) -> Vec<Footprint> {
        let whole = || Footprint::from(root.clone());
        let Some(paths) = self.paths.get(&mention) else {
            return vec![whole()];
        };
        let mut regions: Vec<Footprint> = Vec::new();
        for origin in paths.iter().filter(|origin| &origin.root == root) {
            let mut region = whole();
            let mut value = Some(content);
            for step in &origin.path {
                match step {
                    Step::Field(key) => {
                        region.path.push(FootprintStep::Field(key.clone()));
                        value = value.and_then(|ty| product_field(ty, key));
                    }
                    Step::Checked(key) => {
                        region.path.push(FootprintStep::Index(key.clone()));
                        break;
                    }
                    Step::Apply(key) => {
                        let Some(ty) = value else { break };
                        if !ty.fun_kind().is_some_and(|kind| kind.resolved().is_data()) {
                            break;
                        }
                        region.path.push(FootprintStep::Index(key.clone()));
                        value = match ty.peel_refinements() {
                            Type::Fun { codomain, .. } => Some(codomain.as_ref()),
                            _ => None,
                        };
                    }
                }
            }
            if region.path.is_empty() {
                return vec![region];
            }
            if !regions.iter().any(|other| other.covers(&region)) {
                regions.retain(|other| !region.covers(other));
                regions.push(region);
            }
        }
        if regions.is_empty() {
            regions.push(whole());
        }
        regions
    }
}

impl Walk {
    fn demand(&mut self, origin: Origin) {
        self.reads
            .paths
            .entry(origin.mention)
            .or_default()
            .push(origin);
    }

    fn consume(&mut self, expr: &Expr) {
        if let Some(origin) = self.visit(expr) {
            self.demand(origin);
        }
    }

    /// A type slot can name a snapshot independently of its term uses. Retain
    /// that snapshot's region rather than attempting to infer a demand from a
    /// predicate's encoding.
    fn type_demands(&mut self, expr: &Expr) {
        if self.aliases.is_empty() {
            return;
        }
        expr.walk_type_slots(|ty| {
            for name in crate::ccl::subst::type_free_vars(ty) {
                if let Some(alias) = self.aliases.get_mut(&name) {
                    alias.used = true;
                    let origin = alias.origin.clone();
                    self.demand(origin);
                }
            }
        });
    }

    /// Return the origin of a selection or a compiler-generated alias, leaving
    /// its demand to the consumer. All other value positions consume their
    /// operands rather than forwarding a snapshot.
    fn visit(&mut self, expr: &Expr) -> Option<Origin> {
        stacker::maybe_grow(512 * 1024, 1024 * 1024, || self.visit_node(expr))
    }

    fn visit_node(&mut self, expr: &Expr) -> Option<Origin> {
        self.type_demands(expr);
        match &expr.node {
            TypedExprNode::Var(name) => {
                if let Some(alias) = self.aliases.get_mut(name) {
                    alias.used = true;
                    Some(alias.origin.clone())
                } else if self.muts.contains(name) {
                    Some(Origin {
                        mention: expr.node_id(),
                        root: name.clone(),
                        path: Vec::new(),
                    })
                } else {
                    None
                }
            }
            TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } => {
                let origin = self.visit(bound_expr);
                // A source binding is a value copy, even if all its readers
                // select one field. Only naming machinery forwards demands.
                let synthetic = (binding.name.is_anf_temp() || binding.name.is_mut_read())
                    && binding.user_annotation.is_none()
                    && binding.parameter_mode == ParameterMode::Value;
                if let Some(origin) = origin {
                    if synthetic {
                        let previous = self.aliases.insert(
                            binding.name.clone(),
                            Alias {
                                origin,
                                used: false,
                            },
                        );
                        let result = self.visit(body);
                        let alias = self
                            .aliases
                            .remove(&binding.name)
                            .expect("entered the alias");
                        if !alias.used {
                            self.demand(alias.origin);
                        }
                        if let Some(previous) = previous {
                            self.aliases.insert(binding.name.clone(), previous);
                        }
                        return result;
                    }
                    self.demand(origin);
                }
                self.visit(body)
            }
            TypedExprNode::Apply { function, argument } => {
                if let TypedExprNode::Proj(key) = &function.node {
                    self.consume(function);
                    let mut origin = self.visit(argument)?;
                    origin.path.push(Step::Field(key.clone()));
                    return Some(origin);
                }
                if matches!(
                    function.node,
                    TypedExprNode::Builtin(Builtin::LookupChecked)
                ) && let TypedExprNode::Tuple(parts) = &argument.node
                    && let [collection, key] = parts.as_slice()
                {
                    self.consume(function);
                    self.type_demands(argument);
                    if let Some(mut origin) = self.visit(collection) {
                        origin.path.push(Step::Checked(literal_key(key)));
                        // The result is an Option, not a place inside the cell.
                        self.demand(origin);
                    }
                    self.consume(key);
                    return None;
                }
                let origin = self.visit(function);
                self.consume(argument);
                origin.map(|mut origin| {
                    origin.path.push(Step::Apply(literal_key(argument)));
                    origin
                })
            }
            _ => {
                expr.walk_children(|child| self.consume(child));
                None
            }
        }
    }
}

fn literal_key(expr: &Expr) -> Option<Lit> {
    match &expr.node {
        TypedExprNode::Lit(lit) => Some(lit.clone()),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use super::*;
    use crate::ccl::{BaseType, Occurrence, Refinement, TypedBinding};

    fn pair_type() -> Type {
        Type::Tuple(vec![Type::Base(BaseType::Int), Type::Base(BaseType::Int)])
    }

    fn snapshot(body: impl FnOnce(Name) -> Expr) -> (Expr, Name, NodeId) {
        let root = Name::fresh("root");
        let alias = Name::anf_temp();
        let read = Expr::var(&root);
        let mention = read.node_id();
        let seed = Expr::tuple(vec![Expr::lit(Lit::Int(1)), Expr::lit(Lit::Int(2))]);
        let term = Expr::mut_decl(
            root.clone(),
            Occurrence::mint(),
            Type::mutable(Type::Hole, pair_type()),
            seed,
            Expr::let_in(
                TypedBinding::new_unannotated(alias.clone(), Occurrence::mint()),
                read,
                body(alias),
            ),
        );
        (term, root, mention)
    }

    #[test]
    fn an_unused_snapshot_still_reads_its_value() {
        let (term, root, mention) = snapshot(|_| Expr::lit(Lit::Unit));
        assert_eq!(
            ReadFootprints::collect(&term).regions(mention, &root, &pair_type()),
            [Footprint::from(root)]
        );
    }

    #[test]
    fn a_type_reference_keeps_the_snapshot_region() {
        let (term, root, mention) = snapshot(|alias| {
            let mut projection = Expr::apply(
                Expr::var(&alias),
                Expr::new(TypedExprNode::Proj(ProjKey::Index(0))),
            );
            // A pre-inference type slot names the snapshot as a whole.
            projection.user_annotation = Some(Type::refined_one(
                Type::Base(BaseType::Int),
                Refinement::born(Rc::new(Expr::binop(
                    Expr::var(&alias),
                    crate::ccl::BinOpKind::Compare(crate::ccl::CompareKind::Equals),
                    Expr::var(&alias),
                ))),
            ));
            projection
        });
        assert_eq!(
            ReadFootprints::collect(&term).regions(mention, &root, &pair_type()),
            [Footprint::from(root)]
        );
    }
}
