//! The part of a capability parameter's flow to an output that decides exceptions.
//! Ordinary capability edges between two handlers contribute only reachability.
use super::{Capability, CapabilityVar, CapabilityVarId, Catch, Filter, Step, Vars};
use crate::ccl::Type;
use crate::ccl::infer::solver::Solver;
use crate::ccl::provenance::NodeId;
use crate::ccl::ty::KindPin;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Port {
    Parameter,
    Try(usize),
    Result,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Handler {
    site: NodeId,
    clauses: Vec<Type>,
}

impl Ord for Handler {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.site
            .cmp(&other.site)
            .then_with(|| crate::ccl::ty::cmp_type_lists_for_term(&self.clauses, &other.clauses))
    }
}

impl PartialOrd for Handler {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// Each port of a `try` is its body input; its outgoing edges pass through its
/// ordered clauses. A parameter may reach the result both directly and through a try.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct CatchFlow {
    handlers: Vec<Handler>,
    successors: Successors,
}

type Successors = BTreeMap<Port, BTreeSet<Port>>;

fn reachable_ports(next: &Successors, mut passes: impl FnMut(Port) -> bool) -> BTreeSet<Port> {
    let mut seen = BTreeSet::new();
    let mut work = vec![Port::Parameter];
    while let Some(port) = work.pop() {
        if seen.insert(port)
            && passes(port)
            && let Some(ports) = next.get(&port)
        {
            work.extend(ports);
        }
    }
    seen
}

impl Step {
    fn stops_effects(&self, solver: &Solver) -> bool {
        self.filter.of_causes == Some(false)
            || self
                .filter
                .when_data
                .as_ref()
                .is_some_and(|kind| matches!(kind.resolved_in(solver), KindPin::Compute))
    }

    // A subtraction or an open condition would have to travel with the catch.
    fn has_residual_effect_guard(&self, solver: &Solver) -> bool {
        self.filter
            .when_data
            .as_ref()
            .is_some_and(|kind| matches!(kind.resolved_in(solver), KindPin::Unpinned))
            || self
                .filter
                .stated
                .iter()
                .chain(&self.filter.except)
                .any(Capability::of_causes)
    }
}

impl CatchFlow {
    /// The handlers and generating relations of a symbolic catch expression.
    pub(crate) fn render_native(&self, mut ty: impl FnMut(&Type) -> String) -> String {
        let handlers = self
            .handlers
            .iter()
            .enumerate()
            .map(|(i, h)| {
                format!(
                    "try{i} catches [{}]",
                    h.clauses.iter().map(&mut ty).collect::<Vec<_>>().join(", ")
                )
            })
            .collect::<Vec<_>>();
        let port = |p: &Port| match p {
            Port::Parameter => "parameter".to_string(),
            Port::Result => "result".to_string(),
            Port::Try(i) => format!("try{i}"),
        };
        let edges = self
            .successors
            .iter()
            .flat_map(|(from, tos)| {
                tos.iter()
                    .map(move |to| format!("{} -> {}", port(from), port(to)))
            })
            .collect::<Vec<_>>();
        format!(" catch [{}; {}]", handlers.join(", "), edges.join(", "))
    }

    /// Eliminate the intermediate capability variables. Walk back from the results,
    /// remembering the next handler, then keep the edges reachable from this parameter.
    /// Revisited variables with the same next handler already contribute all their edges.
    pub(super) fn between(
        solver: &mut Solver,
        inputs: &HashSet<CapabilityVarId>,
        targets: &[Rc<CapabilityVar>],
    ) -> Result<Option<Rc<Self>>, ()> {
        if solver.capability_run().try_edges.is_empty() {
            return Ok(None);
        }
        let mut work: Vec<_> = targets
            .iter()
            .map(|v| (Rc::clone(v), Port::Result, false))
            .collect();
        let mut seen = HashSet::new();
        let mut indexed = HashMap::new();
        let mut catches = Vec::new();
        let mut next = Successors::new();
        // A residual guard on a retained segment needs its own contract relation.
        // Keep it until reachability establishes whether this parameter uses that segment.
        let mut guarded = HashSet::new();
        while let Some((target, to, guarded_after)) = work.pop() {
            if !seen.insert((target.uid, to, guarded_after)) {
                continue;
            }
            if inputs.contains(&target.uid) {
                next.entry(Port::Parameter).or_default().insert(to);
                if guarded_after {
                    guarded.insert(Port::Parameter);
                }
            }
            let mut before = target.incoming_chains(solver);
            for source in target.state(solver).pushed_from.values() {
                before.extend(
                    source
                        .state(solver)
                        .out
                        .iter()
                        .filter(|(v, _)| v.uid == target.uid)
                        .map(|(_, chain)| (Rc::clone(source), Rc::clone(chain))),
                );
            }
            for (source, chain) in before {
                if chain.iter().any(|s| s.stops_effects(solver)) {
                    continue;
                }
                let mut downstream = to;
                let mut guard = guarded_after;
                for step in chain.iter().rev() {
                    if let Some(catch) = &step.filter.catches {
                        let i = *indexed
                            .entry((step.source.uid, Rc::as_ptr(catch)))
                            .or_insert_with(|| {
                                catches.push(Rc::clone(catch));
                                catches.len() - 1
                            });
                        let port = Port::Try(i);
                        next.entry(port).or_default().insert(downstream);
                        if guard {
                            guarded.insert(port);
                        }
                        guard = false;
                        downstream = port;
                    }
                    guard |= step.has_residual_effect_guard(solver);
                }
                work.push((source, downstream, guard));
            }
        }
        let reachable = reachable_ports(&next, |_| true);
        let mut handlers = Vec::new();
        let mut reindex = HashMap::new();
        for port in &reachable {
            if let Port::Try(i) = port {
                let catch = &catches[*i];
                reindex.insert(*port, Port::Try(handlers.len()));
                handlers.push(Handler {
                    site: catch.node,
                    clauses: catch.resolved_clauses(solver),
                });
            }
        }
        if handlers.is_empty() {
            return Ok(None);
        }
        if guarded.iter().any(|port| reachable.contains(port)) {
            return Err(());
        }
        let index = |p| reindex.get(&p).copied().unwrap_or(p);
        let successors = next
            .into_iter()
            .filter(|(p, _)| reachable.contains(p))
            .map(|(p, tos)| (index(p), tos.into_iter().map(index).collect()))
            .collect();
        Ok(Some(Rc::new(Self {
            handlers,
            successors,
        })))
    }

    pub(crate) fn types(&self) -> impl Iterator<Item = &Type> {
        self.handlers.iter().flat_map(|handler| &handler.clauses)
    }

    pub(crate) fn types_mut(&mut self) -> impl Iterator<Item = &mut Type> {
        self.handlers
            .iter_mut()
            .flat_map(|handler| &mut handler.clauses)
    }

    /// Types removed on every route. These are the exclusions a surface clause
    /// can state. The ordered clauses themselves still check partial catches at a use.
    pub(super) fn excluded_types(&self, vars: &mut dyn Vars) -> Vec<&Type> {
        if self.successors[&Port::Parameter].contains(&Port::Result) {
            return Vec::new();
        }
        let mut excluded = Vec::new();
        for candidate in self.types() {
            if excluded.contains(&candidate) {
                continue;
            }
            let reachable = reachable_ports(&self.successors, |port| match port {
                Port::Try(i) => !self.handlers[i]
                    .clauses
                    .iter()
                    .any(|clause| super::covers(vars, candidate, clause)),
                _ => true,
            });
            if !reachable.contains(&Port::Result) {
                excluded.push(candidate);
            }
        }
        excluded
    }

    /// Restore ordinary solver edges at a use. The input of each try is separate
    /// so partial coverage is checked even if another path also lets the raise escape.
    pub(crate) fn link(
        &self,
        solver: &mut Solver,
        param: &Rc<CapabilityVar>,
        output: &Rc<CapabilityVar>,
        occurrence: &super::ClauseParam,
    ) {
        for flow in self.relations(solver, param, output, occurrence) {
            flow.target.flows_from(solver, &flow.source, flow.filter);
        }
    }

    pub(crate) fn relations(
        &self,
        solver: &mut Solver,
        param: &Rc<CapabilityVar>,
        output: &Rc<CapabilityVar>,
        occurrence: &super::ClauseParam,
    ) -> Vec<super::CapabilityFlow> {
        let mut relations = Vec::new();
        let level = output.level(solver);
        let handlers: Vec<_> = self
            .handlers
            .iter()
            .map(|handler| {
                (
                    CapabilityVar::fresh(solver, level, output.telescope()),
                    Rc::new(Catch::new(handler.site, handler.clauses.clone())),
                )
            })
            .collect();
        let variable = |p| match p {
            Port::Parameter => param,
            Port::Result => output,
            Port::Try(i) => &handlers[i].0,
        };
        for (&from, tos) in &self.successors {
            let catches = match from {
                Port::Try(i) => Some(Rc::clone(&handlers[i].1)),
                _ => None,
            };
            for &to in tos {
                relations.push(super::CapabilityFlow {
                    source: Rc::clone(variable(from)),
                    target: Rc::clone(variable(to)),
                    filter: Filter {
                        of_causes: Some(true),
                        catches: catches.clone(),
                        except: if to == Port::Result {
                            occurrence.except.clone()
                        } else {
                            BTreeSet::new()
                        },
                        ..Default::default()
                    },
                });
            }
        }
        relations
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::capabilities::Effect;
    use crate::ccl::{BaseType, infer_var::Telescope};

    #[test]
    fn excluding_a_raise_does_not_check_partial_handler_coverage() {
        use crate::ccl::capabilities::{
            CapabilityCheckpoint, LocatedCapability, Raised, partly_caught,
        };
        use crate::ccl::ty::TypeParam;

        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let checkpoint = CapabilityCheckpoint::of(solver);
        let input = CapabilityVar::fresh(solver, 0, &scope);
        let caught = CapabilityVar::fresh(solver, 0, &scope);
        let excluded = CapabilityVar::fresh(solver, 0, &scope);
        let int = Type::Base(BaseType::Int);
        let site = NodeId::fresh();
        caught.flows_from(
            solver,
            &input,
            Filter {
                catches: Some(Rc::new(Catch::new(site, vec![int.clone()]))),
                ..Default::default()
            },
        );
        excluded.flows_from(
            solver,
            &input,
            Filter {
                except: [Capability::Causes(Effect::Raise(Raised::at(
                    NodeId::fresh(),
                    int,
                )))]
                .into(),
                ..Default::default()
            },
        );
        let a = Type::Param(TypeParam::opened("A", 0, None, None));
        let item = Capability::Causes(Effect::Raise(Raised::at(NodeId::fresh(), a.clone())));
        input.record(
            solver,
            LocatedCapability {
                item: item.clone(),
                at: None,
            },
        );
        super::super::exceptions_settled(solver);

        assert!(excluded.resolved(solver).iter().any(|c| c.item == item));
        assert!(caught.resolved(solver).is_empty());
        let errors = partly_caught(solver, checkpoint);
        assert!(matches!(errors.as_slice(), [error] if error.node == site && error.raised == a));
    }

    #[test]
    fn a_symbolic_caught_clause_instantiates_as_live_flow_relations() {
        use crate::ccl::capabilities::{
            Capabilities, CapabilityPremise, LocatedCapability, Raised,
        };
        use crate::ccl::infer::solver::PolyScheme;
        use crate::ccl::ty::{PolyParam, TypeParam};
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let input = CapabilityVar::fresh(solver, 1, &scope);
        let output = CapabilityVar::fresh(solver, 1, &scope);
        let int = Type::Base(BaseType::Int);
        output.flows_from(
            solver,
            &input,
            Filter {
                catches: Some(Rc::new(Catch::new(NodeId::fresh(), vec![int.clone()]))),
                ..Default::default()
            },
        );
        let bound = Type::Nominal(crate::ccl::nominal::effect(), Vec::new());
        let parameter = TypeParam::opened("E", 1, Some(bound.clone()), None);
        let occurrence = super::super::ClauseParam::whole(Rc::clone(&parameter), true)
            .crossing_catches(solver, &[input.uid].into(), &[output])
            .unwrap();
        assert!(occurrence.catches.is_some());
        let formal = CapabilityVar::declare(1, scope.clone(), Default::default());
        let body = Type::fun(int.clone(), int.clone())
            .with_capabilities(Capabilities::var(Rc::clone(&formal)));
        let mut scheme = PolyScheme::poly(0, body);
        let poly = Rc::make_mut(&mut scheme.polymorphic);
        poly.params.push(PolyParam::with_bound(
            Rc::clone(&parameter),
            Some(bound),
            None,
        ));
        poly.capability_scheme.parameters.push(Rc::clone(&formal));
        poly.capability_scheme
            .premises
            .push(CapabilityPremise::Contains {
                owner: formal,
                value: LocatedCapability {
                    item: Capability::Param(occurrence),
                    at: None,
                },
            });
        let at = NodeId::fresh();
        let instance =
            scheme.instantiate_with_params(solver, 0, &scope, at.into(), &[], Default::default());
        let parameter = Rc::clone(&instance.clause_parameters[&parameter.id]);
        let Type::Fun { capabilities, .. } = instance.ty else {
            panic!()
        };
        let output = capabilities.provided_var().unwrap();
        assert!(
            instance
                .capability_scheme
                .premises
                .iter()
                .all(|p| matches!(p, CapabilityPremise::Flows(_)))
        );
        assert_eq!(output.generating_flows(solver).len(), 0);
        assert!(instance.capability_scheme.emit(solver, at).is_empty());
        let caught = Capability::Causes(Effect::Raise(Raised::at(NodeId::fresh(), int)));
        let escaping = Capability::Causes(Effect::Raise(Raised::at(
            NodeId::fresh(),
            Type::Base(BaseType::Bool),
        )));
        for item in [caught.clone(), escaping.clone()] {
            parameter.record(solver, LocatedCapability { item, at: None });
        }
        super::super::exceptions_settled(solver);
        let actual: Vec<_> = output.resolved(solver).iter().cloned().collect();
        assert!(actual.iter().any(|c| c.item == escaping));
        assert!(!actual.iter().any(|c| c.item == caught));
    }

    #[test]
    fn a_separate_filtered_input_does_not_block_a_catch_relation() {
        let solver = &mut Solver::new();
        let scope = Telescope::empty();
        let plain = CapabilityVar::fresh(solver, 1, &scope);
        let filtered = CapabilityVar::fresh(solver, 1, &scope);
        let body = CapabilityVar::fresh(solver, 1, &scope);
        let output = CapabilityVar::fresh(solver, 1, &scope);
        body.flows_from(solver, &plain, Filter::default());
        body.flows_from(
            solver,
            &filtered,
            Filter {
                except: [Capability::Causes(Effect::RunTransaction)].into(),
                ..Default::default()
            },
        );
        output.flows_from(
            solver,
            &body,
            Filter {
                catches: Some(Rc::new(Catch::new(
                    NodeId::fresh(),
                    vec![Type::Base(BaseType::Int)],
                ))),
                ..Default::default()
            },
        );
        let outputs = &[output];
        assert!(
            CatchFlow::between(solver, &[plain.uid].into(), outputs)
                .unwrap()
                .is_some()
        );
        assert!(CatchFlow::between(solver, &[filtered.uid].into(), outputs).is_err());
    }
}
