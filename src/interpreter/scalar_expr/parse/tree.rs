//! An application extends its children's instructions in place. If it cannot,
//! keep the children's maps and pass the application to ordinary conversion.
use super::*;

pub(crate) type Program<'e> = (Vec<&'e Expr>, Fused);

/// A child and all its descendants are consecutive in postorder.
struct Child<'e> {
    expr: &'e Expr,
    first: usize,
    code: std::ops::Range<usize>,
    inputs: std::ops::Range<usize>,
    output: Option<(Slot, Extent)>,
}

#[derive(Default)]
pub(crate) struct ValueTree<'e> {
    children: Vec<Child<'e>>,
    /// Children before parents. None means ordinary conversion without a second parse.
    pub(crate) ready: Vec<(&'e Expr, Option<Program<'e>>)>,
}

impl<'e> ValueTree<'e> {
    pub(crate) fn prefix(
        &mut self,
        chain: &'e [Expr],
        extent_of: &dyn Fn(&Type) -> Option<Extent>,
    ) -> Option<Program<'e>> {
        let root = chain.first()?;
        if !matches!(root.node, TypedExprNode::Apply { .. }) {
            return None;
        }
        let mut parser = Parser::new(extent_of);
        let value = self.value(root, &mut parser);
        // convert_chain handles the root on failure. Only save its children.
        if self.children.pop().is_none() {
            self.ready.pop();
            return None;
        }
        if let Some(fused) = value.and_then(|v| parse_prefix(&mut parser, v, chain, Start::Value)) {
            return Some(finish(parser.inputs, fused));
        }
        self.seal(0, &parser);
        None
    }

    fn value(&mut self, e: &'e Expr, p: &mut Parser<'_, 'e>) -> Option<Val> {
        crate::util::ensure_sufficient_stack(|| match &e.node {
            TypedExprNode::Lit(_) => Parser::literal(e),
            TypedExprNode::Tuple(fields) => fields
                .iter()
                .map(|field| self.value(field, p))
                .collect::<Option<Vec<_>>>()
                .map(Val::Tuple),
            TypedExprNode::Apply { argument, function } => {
                let first = self.children.len();
                let (code, inputs, ops) = (p.instrs.len(), p.inputs.len(), p.ops);
                if matches!(function.node, TypedExprNode::Builtin(_))
                    && !e.ty.is_collection()
                    && let Some(arg) = self.value(argument, p)
                    && let Some(v) = p.step(function, arg)
                {
                    let output = match &v {
                        Val::Slot(slot, extent) if p.ops - ops >= 2 && has_view(extent) => {
                            Some((*slot, extent.clone()))
                        }
                        _ => None,
                    };
                    self.children.push(Child {
                        expr: e,
                        first,
                        code: code..p.instrs.len(),
                        inputs: inputs..p.inputs.len(),
                        output,
                    });
                    return Some(v);
                }
                self.seal(first, p);
                p.truncate(code);
                p.inputs.truncate(inputs);
                p.ops = ops;
                self.ready.push((e, None));
                p.external(e)
            }
            _ => p.external(e),
        })
    }

    /// Take the largest complete programs, skipping each one's descendants.
    fn seal(&mut self, first: usize, p: &Parser<'_, 'e>) {
        let base = self.ready.len();
        while self.children.len() > first {
            let child = self.children.pop().unwrap();
            let program = child.extract(p);
            if program.is_some() {
                self.children.truncate(child.first);
            }
            self.ready.push((child.expr, program));
        }
        self.ready[base..].reverse();
    }
}

impl<'e> Child<'e> {
    fn extract(&self, p: &Parser<'_, 'e>) -> Option<Program<'e>> {
        let (root, codomain) = self.output.as_ref()?;
        let inputs = p.inputs[self.inputs.clone()].to_vec();
        let fields: HashMap<_, _> = self
            .inputs
            .clone()
            .enumerate()
            .map(|(local, outer)| (tuple_field(outer), tuple_field(local)))
            .collect();
        // Keep calculations in evaluation order. The result may also reuse a
        // slot emitted for a sibling, outside this child's range.
        let roots = self.code.clone().map(|i| i as Slot).chain([*root]);
        let mut program = p.copy_program(roots, |_, _| None)?;
        if !program.constructors_build_only_the_result() {
            return None;
        }
        for op in &mut program.instrs {
            if let Instr::Input { path } | Instr::Is { path, .. } = op {
                path[0] = fields.get(&path[0])?.clone();
            }
        }
        Some(finish(
            inputs,
            Fused {
                program,
                codomain: codomain.clone(),
                consumed: 1,
            },
        ))
    }
}

fn finish(inputs: Vec<&Expr>, mut fused: Fused) -> Program<'_> {
    if inputs.len() == 1 {
        for op in &mut fused.program.instrs {
            if let Instr::Input { path } | Instr::Is { path, .. } = op {
                path.remove(0);
            }
        }
    }
    (inputs, fused)
}
