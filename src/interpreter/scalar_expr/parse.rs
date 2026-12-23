//! Recognize an element-wise chain as a [`ScalarProgram`]: [`fuse_prefix`].

mod join;

use std::collections::HashMap;

use smol_str::SmolStr;

use super::{Fused, Instr, ScalarProgram, Slot, constructs, has_view, value_extent};

use crate::ccl::{Builtin, Expr, FieldKey, Name, ProjKey, Type, TypedExprNode};
use crate::interpreter::binop::compared_fields;
use crate::interpreter::operator_conversion::expr_to_value;
use crate::interpreter::{
    BaseType, BinOpKind as InterpreterBinOp, CompareKind, Extent, LogicKind, Tile, UnaryOpKind,
    Value, binop_output_extent, primitive_result_column, tuple_field,
};

/// A value during recognition. Products retain their fields without emitting record instructions;
/// operations read individual fields, and [`Parser::output`] materializes result records.
#[derive(Clone)]
enum Val {
    /// The chain's input, or a field path into it, not yet read into a slot, with the extent of
    /// its values. An empty path is the input itself.
    Read(Vec<SmolStr>, Extent),
    /// A computed column, with the extent of its values.
    Slot(Slot, Extent),
    /// A closed value, the same at every position, with its extent: held as a value until an
    /// operation reads a base value of it as a column, or a comparison takes a record apart.
    Const(Value, Extent),
    /// The arms of a `zip` of a tuple, which a binary operation takes its operands from.
    Tuple(Vec<Val>),
    /// The arms of a `zip` of a record, by name.
    Record(Vec<(SmolStr, Val)>),
    /// The payload of a variant at `tag`, with the extent of the whole union: what a
    /// `variant_wrap` builds, or a variant constant. Only [`Parser::output`] reads it.
    Wrap(FieldKey, Box<Val>, Extent),
    /// A `Case` that constructs, or a primitive answering a union, with its extent. Only
    /// [`Parser::output`] reads it, and a `Tag` gate whose conditional is applied to it or to a
    /// `let` variable holding it.
    Built(Slot, Extent),
}

impl Val {
    /// Computed columns supplied to a conditional by its input value. The instruction
    /// table also holds nodes interned while parsing siblings, for structural gate proofs.
    fn available_slots(&self, slots: &mut Vec<Slot>) {
        match self {
            Self::Slot(slot, _) | Self::Built(slot, _) => slots.push(*slot),
            Self::Tuple(items) => items.iter().for_each(|item| item.available_slots(slots)),
            Self::Record(fields) => fields
                .iter()
                .for_each(|(_, value)| value.available_slots(slots)),
            Self::Wrap(_, payload, _) => payload.available_slots(slots),
            Self::Read(..) | Self::Const(..) => {}
        }
    }
}

/// The value of an `==` or `!=` comparison as [`Parser::comparison`] reads it.
enum Comparison {
    /// A column of `Bool`s in this slot.
    Computed(Slot),
    /// The same answer at every row, known while parsing.
    Decided(bool),
}

struct Parser<'t, 'e> {
    /// Independent operands, in field order. Empty for a chain over a supplied column.
    inputs: Vec<&'e Expr>,
    /// The extent of a type, as operator conversion reads it. The parser reads a union's arms
    /// from it, since the payload of a `variant_wrap` or of a variant constant names only its own
    /// arm.
    extent_of: &'t dyn Fn(&Type) -> Option<Extent>,
    /// The instructions emitted so far. Instructions are appended, and removed only by
    /// [`Parser::truncate`].
    instrs: Vec<Instr>,
    /// The slot of each instruction emitted so far other than a constructor, so an equal
    /// instruction is one slot: a path read twice, a constant written twice, or an operation on
    /// the same slots computed twice ([`Parser::emit`]).
    slots: HashMap<Instr, Slot>,
    /// How many operations the chain read so far. The identity, a composition of others, a `let`
    /// and a variable count as none, a `zip` as two whatever its arity, and every other element
    /// as one. A prefix is taken only when it reads two or more ([`fuse_prefix`]), so a `zip`
    /// alone is taken. A filter's predicate has no minimum ([`fuse_predicate`]).
    ops: usize,
    /// How many `Tag` arms the parse opened, which numbers their payload placeholders.
    placeholders: usize,
    /// The value of each `let` variable in scope, innermost last ([`Parser::step`]).
    lets: Vec<(Name, Val)>,
}

impl<'t, 'e> Parser<'t, 'e> {
    /// A parser that has read nothing.
    fn new(extent_of: &'t dyn Fn(&Type) -> Option<Extent>) -> Self {
        Parser {
            inputs: Vec::new(),
            extent_of,
            instrs: Vec::new(),
            slots: HashMap::new(),
            ops: 0,
            placeholders: 0,
            lets: Vec::new(),
        }
    }

    /// The slot of `instr`: an equal instruction's slot when one was emitted, or a new one. An
    /// instruction's value is a function of its fields and of the slots it reads, so equal
    /// instructions compute equal columns. Constructors are always new, since a later constructor
    /// or `Case` reads each where it is built
    /// ([`ScalarProgram::constructors_build_only_the_result`]).
    fn emit(&mut self, instr: Instr) -> Slot {
        if let Some(&slot) = self.slots.get(&instr) {
            return slot;
        }
        let slot = self.instrs.len() as Slot;
        if !instr.is_constructor() {
            self.slots.insert(instr.clone(), slot);
        }
        self.instrs.push(instr);
        slot
    }

    /// Discard instructions from `len` onward, with their entries in [`Parser::slots`]. Keep the
    /// operation count: probing an output must not undo the count accumulated by
    /// [`Parser::step`].
    fn truncate(&mut self, len: usize) {
        for instr in self.instrs.drain(len..) {
            if !instr.is_constructor() {
                self.slots.remove(&instr);
            }
        }
    }

    /// Return a scalar slot, emitting an input or constant instruction when needed. Records and
    /// tuples have no scalar slot. Repeated reads of one input path share an instruction.
    fn column(&mut self, v: &Val) -> Option<(Slot, Extent)> {
        match v {
            Val::Slot(slot, extent) => Some((*slot, extent.clone())),
            Val::Read(path, extent) if has_view(extent) => Some((self.input(path), extent.clone())),
            Val::Const(value, extent) if has_view(extent) => {
                Some((self.emit(Instr::Const(value.clone())), extent.clone()))
            }
            Val::Read(..)
            | Val::Const(..)
            | Val::Tuple(_)
            | Val::Record(_)
            | Val::Wrap(..)
            | Val::Built(..) => None,
        }
    }

    /// The `Input` instruction reading `path`.
    fn input(&mut self, path: &[SmolStr]) -> Slot {
        self.emit(Instr::Input {
            path: path.to_vec(),
        })
    }

    /// An input or constant with no view as a slot: a `Unit` one, or a union read from the input.
    /// Only a constructor reads the slot, copying its rows.
    fn copied(&mut self, v: &Val) -> Option<(Slot, Extent)> {
        match v {
            Val::Read(path, extent @ (Extent::Base(BaseType::Unit) | Extent::Union(_))) => {
                Some((self.input(path), extent.clone()))
            }
            Val::Const(value @ Value::Unit, extent) => {
                Some((self.emit(Instr::Const(value.clone())), extent.clone()))
            }
            _ => None,
        }
    }

    /// `value` at every position, with `extent` the extent of its values. A variant constant is
    /// the [`Val::Wrap`] of its payload, so it builds a column as a `variant_wrap` does. A variant
    /// has no value here when its extent is not a [plain](is_plain) union holding its tag.
    fn constant(value: Value, extent: Extent) -> Option<Val> {
        match value {
            Value::Union { tag, inner } => {
                let Extent::Union(arms) = &extent else {
                    return None;
                };
                if !is_plain(&extent) {
                    return None;
                }
                let payload = Self::constant(*inner, arms.get(&tag)?.clone())?;
                Some(Val::Wrap(tag, Box::new(payload), extent))
            }
            value => Some(Val::Const(value, extent)),
        }
    }

    /// The fields of a record `v`, each as the value of that field: the arms of a product built in
    /// the chain, a tuple's by [`tuple_field`] name, and the fields of a record read from the input
    /// or held as a constant. A value that is not a record has none.
    fn fields_of(v: &Val) -> Option<HashMap<SmolStr, Val>> {
        match v {
            Val::Tuple(items) => Some(
                items
                    .iter()
                    .enumerate()
                    .map(|(i, item)| (tuple_field(i), item.clone()))
                    .collect(),
            ),
            Val::Record(arms) => Some(arms.iter().cloned().collect()),
            Val::Read(path, extent) => Some(
                extent
                    .record_fields()?
                    .iter()
                    .map(|(name, field)| {
                        let mut path = path.clone();
                        path.push(name.clone());
                        (name.clone(), Val::Read(path, field.clone()))
                    })
                    .collect(),
            ),
            Val::Const(Value::Record(values), extent) => {
                let extents = extent.record_fields()?;
                extents
                    .iter()
                    .map(|(name, field_extent)| {
                        let field =
                            Self::constant(values.get(name)?.clone(), field_extent.clone())?;
                        Some((name.clone(), field))
                    })
                    .collect()
            }
            _ => None,
        }
    }

    /// Read a payload at its constructor's declared type. A record argument can carry
    /// extra fields after inlining, including inside another record or variant.
    fn payload_at(value: Val, target: &Extent) -> Option<Val> {
        match (value, target) {
            (Val::Built(slot, extent), _) => {
                (extent == *target).then_some(Val::Built(slot, extent))
            }
            (value, Extent::Record(fields)) => {
                let mut source = Self::fields_of(&value)?;
                let fields = fields
                    .iter()
                    .map(|(name, extent)| {
                        Some((
                            name.clone(),
                            Self::payload_at(source.remove(name)?, extent)?,
                        ))
                    })
                    .collect::<Option<_>>()?;
                Some(Val::Record(fields))
            }
            (Val::Wrap(tag, payload, _), Extent::Union(arms)) => {
                let payload = Self::payload_at(*payload, arms.get(&tag)?)?;
                Some(Val::Wrap(tag, Box::new(payload), target.clone()))
            }
            (Val::Read(path, extent), Extent::Union(_)) => {
                (extent == *target).then_some(Val::Read(path, extent))
            }
            (value, _) => Some(value),
        }
    }

    /// `op` applied to the pair `cur` holds, as a binary operation's point-free form takes its
    /// operands.
    fn pair_operation(&mut self, op: InterpreterBinOp, cur: &Val) -> Option<Val> {
        let (slot, extent) = match cur {
            Val::Tuple(items) => {
                let [a, b] = items.as_slice() else {
                    return None;
                };
                self.operation(op, a, b)?
            }
            // Simplification removes an identity zip. A binary operation then
            // reads the pair directly from the input column.
            Val::Read(..) => {
                let fields = Self::fields_of(cur)?;
                if fields.len() != 2 {
                    return None;
                }
                self.operation(
                    op,
                    fields.get(&tuple_field(0))?,
                    fields.get(&tuple_field(1))?,
                )?
            }
            _ => return None,
        };
        Some(Val::Slot(slot, extent))
    }

    /// `p` applied to `cur`: the argument for one parameter, and the tuple of the arguments for
    /// several, as lowering applies it ([`crate::primitive`]). `result` is the extent of its
    /// declared result type. Lowering checked that type against `p`'s signature. A result whose
    /// columns are not the ones `p` answers is left to conversion, which refuses it.
    fn primitive(
        &mut self,
        p: crate::primitive::Primitive,
        result: Extent,
        cur: &Val,
    ) -> Option<Val> {
        if Tile::from_values(Vec::new(), &result) != primitive_result_column(p) {
            return None;
        }
        let args = match (p.arity(), cur) {
            (1, one) => vec![self.column(one)?.0],
            (n, Val::Tuple(items)) if items.len() == n => items
                .iter()
                .map(|item| Some(self.column(item)?.0))
                .collect::<Option<Vec<_>>>()?,
            _ => return None,
        };
        let slot = self.emit(Instr::Prim(p, args));
        Some(if constructs(p) {
            Val::Built(slot, result)
        } else {
            Val::Slot(slot, result)
        })
    }

    /// `a op b` for a binary operation. `==` and `!=` read as [`Parser::comparison`] reads them. A
    /// comparison decided while parsing computes no column, so it has no program here.
    fn operation(&mut self, op: InterpreterBinOp, a: &Val, b: &Val) -> Option<(Slot, Extent)> {
        let InterpreterBinOp::Compare(kind @ (CompareKind::Equals | CompareKind::NotEquals)) = op
        else {
            let ((a, _), (b, _)) = (self.column(a)?, self.column(b)?);
            return Some((self.emit(Instr::Bin(op, a, b)), binop_output_extent(op)));
        };
        match self.comparison(kind, a, b)? {
            Comparison::Computed(slot) => Some((slot, Extent::Base(BaseType::Bool))),
            Comparison::Decided(_) => None,
        }
    }

    /// `a == b` or `a != b`, as `kind` names, by the rules `apply_binop_into` evaluates it by:
    ///
    /// - Two `unit` values are equal at every row.
    /// - Two variants of one tag compare their payloads, and two of different tags differ at every
    ///   row.
    /// - Two records compare field by field over the fields [`compared_fields`] names: `==` is the
    ///   conjunction of the fields' comparisons and `!=` their disjunction. A field decided while
    ///   parsing drops out of the join when its answer is the join's identity, `true` under `and`
    ///   and `false` under `or`. Any other decided field decides the whole comparison.
    ///
    /// A record's fields are the ones its extent names, inside a variant's payload as at the top
    /// level. A record against anything but a record, a variant against anything but a variant, a
    /// union read from the input, and two records sharing no field have no program.
    fn comparison(&mut self, kind: CompareKind, a: &Val, b: &Val) -> Option<Comparison> {
        let equals = kind == CompareKind::Equals;
        let is_unit = |v: &Val| {
            matches!(
                v,
                Val::Read(_, Extent::Base(BaseType::Unit)) | Val::Const(Value::Unit, _)
            )
        };
        if is_unit(a) && is_unit(b) {
            return Some(Comparison::Decided(equals));
        }
        if let (Val::Wrap(a_tag, a, _), Val::Wrap(b_tag, b, _)) = (a, b) {
            if a_tag != b_tag {
                return Some(Comparison::Decided(!equals));
            }
            return self.comparison(kind, a, b);
        }
        let (left, right) = match (Self::fields_of(a), Self::fields_of(b)) {
            (None, None) => {
                let ((a, _), (b, _)) = (self.column(a)?, self.column(b)?);
                let op = InterpreterBinOp::Compare(kind);
                return Some(Comparison::Computed(self.emit(Instr::Bin(op, a, b))));
            }
            (Some(left), Some(right)) => (left, right),
            _ => return None,
        };
        let join = InterpreterBinOp::BoolLogic(if equals {
            LogicKind::And
        } else {
            LogicKind::Or
        });
        // In name order, so that equal chains give equal programs.
        let mut fields: Vec<_> = compared_fields(&left, &right).collect();
        if fields.is_empty() {
            return None;
        }
        fields.sort_by_key(|(name, ..)| *name);
        let start = self.instrs.len();
        let mut joined: Option<Slot> = None;
        for (_, l, r) in fields {
            match self.comparison(kind, l, r)? {
                Comparison::Decided(answer) if answer == equals => {}
                Comparison::Decided(answer) => {
                    // The answer reads no column the earlier fields computed, and no value outside
                    // this comparison holds a slot emitted after `start`.
                    self.truncate(start);
                    return Some(Comparison::Decided(answer));
                }
                Comparison::Computed(slot) => {
                    joined = Some(match joined {
                        None => slot,
                        Some(prev) => self.emit(Instr::Bin(join, prev, slot)),
                    });
                }
            }
        }
        Some(joined.map_or(Comparison::Decided(equals), Comparison::Computed))
    }

    /// A projection extends an input path or selects the symbolic arm of a computed
    /// product. The latter needs no intermediate record column.
    fn project(v: Val, key: &ProjKey) -> Option<Val> {
        match v {
            Val::Read(mut path, extent) => {
                let name = key.runtime_key();
                let field = extent.record_fields()?.get(&name)?.clone();
                path.push(name);
                Some(Val::Read(path, field))
            }
            Val::Tuple(items) => items.into_iter().nth(key.tuple_index()?),
            Val::Record(fields) => {
                let name = key.runtime_key();
                fields.into_iter().find(|(k, _)| *k == name).map(|(_, v)| v)
            }
            _ => None,
        }
    }

    /// An ordinary operator with a plain result can supply an input to its parent.
    fn external(&mut self, e: &'e Expr) -> Option<Val> {
        let extent = (self.extent_of)(&e.ty)?;
        if !is_plain(&extent) {
            return None;
        }
        let path = vec![tuple_field(self.inputs.len())];
        self.inputs.push(e);
        Some(Val::Read(path, extent))
    }

    fn literal(e: &Expr) -> Option<Val> {
        let v = expr_to_value(e).ok()?;
        let t = value_extent(&v)?;
        Self::constant(v, t)
    }

    fn step(&mut self, e: &'e Expr, cur: Val) -> Option<Val> {
        if let TypedExprNode::Var(name) = &e.node
            && let Some((_, value)) = self.lets.iter().rev().find(|(bound, _)| bound == name)
        {
            return Some(value.clone());
        }
        self.ops += match &e.node {
            TypedExprNode::Compose(_)
            | TypedExprNode::Builtin(Builtin::Id)
            | TypedExprNode::Let { .. }
            | TypedExprNode::Var(_) => 0,
            TypedExprNode::Apply { function, .. }
                if matches!(function.node, TypedExprNode::Builtin(Builtin::Zip)) =>
            {
                2
            }
            _ => 1,
        };
        match &e.node {
            TypedExprNode::Compose(elts) => elts.iter().try_fold(cur, |cur, e| self.step(e, cur)),
            TypedExprNode::Builtin(Builtin::Id) => Some(cur),
            // `let 𝑣 = 𝑒 in 𝑏` reads `𝑒` at the rows the `let` reads, once, and each `𝑣` in `𝑏`
            // reads that value whatever it is applied to. Conversion compiles the same: it fans
            // the input to `𝑒` and `𝑏`, and reads the variable off the bound operator
            // (`compile_let_binding`).
            TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } => {
                let bound = self.step(bound_expr, cur.clone())?;
                self.lets.push((binding.name.clone(), bound));
                let value = self.step(body, cur);
                self.lets.pop();
                value
            }
            TypedExprNode::Proj(key) => Self::project(cur, key),
            TypedExprNode::Builtin(Builtin::BinOp(op)) => self.pair_operation((*op).into(), &cur),
            TypedExprNode::Builtin(Builtin::Primitive(p)) => {
                let result = (self.extent_of)(&e.ty.codomain()?)?;
                self.primitive(*p, result, &cur)
            }
            TypedExprNode::Builtin(b @ (Builtin::Neg | Builtin::NotFn)) => {
                let (a, operand) = self.column(&cur)?;
                let op = match b {
                    Builtin::Neg => UnaryOpKind::Neg,
                    _ => UnaryOpKind::Not,
                };
                let extent = op.output_extent(&operand);
                Some(Val::Slot(self.emit(Instr::Un(op, a)), extent))
            }
            // A union read from the input is tested row by row. One the chain built holds a single
            // arm, so the test is decided while parsing.
            TypedExprNode::Builtin(Builtin::VariantIs(tag)) => match cur {
                Val::Read(path, extent @ Extent::Union(_)) if is_plain(&extent) => {
                    let tag = tag.clone();
                    Some(Val::Slot(
                        self.emit(Instr::Is { tag, path }),
                        Extent::Base(BaseType::Bool),
                    ))
                }
                Val::Wrap(built, _, _) => {
                    Self::constant(Value::Bool(built == *tag), Extent::Base(BaseType::Bool))
                }
                _ => None,
            },
            // The union's arms come from the node's codomain, since the payload names only `tag`.
            // A union with an arm that holds a collection is a union of tiles
            // (`Tiling::from_extent`), not a column, so its wrap keeps the `VariantWrap` operator.
            TypedExprNode::Builtin(Builtin::VariantWrap(tag)) => {
                let extent = (self.extent_of)(&e.ty.codomain()?)?;
                let Extent::Union(arms) = &extent else {
                    return None;
                };
                if !is_plain(&extent) {
                    return None;
                }
                let payload = Self::payload_at(cur, arms.get(tag)?)?;
                Some(Val::Wrap(tag.clone(), Box::new(payload), extent))
            }
            TypedExprNode::DisjointJoin(operands) => self.join(e, operands, cur),
            TypedExprNode::Apply { argument, function } => match &function.node {
                // `𝑐 ▷ const` for a closed value: the same value at every position. A variant
                // value names only its own arm, so a value holding one takes its extent from the
                // node's codomain.
                TypedExprNode::Builtin(Builtin::Const) => {
                    let value = expr_to_value(argument).ok()?;
                    let extent = match value_extent(&value) {
                        Some(extent) => extent,
                        None => (self.extent_of)(&e.ty.codomain()?)?,
                    };
                    Self::constant(value, extent)
                }
                // Every arm is a function of the value the zip is applied to.
                TypedExprNode::Builtin(Builtin::Zip) => match &argument.node {
                    TypedExprNode::Tuple(arms) => arms
                        .iter()
                        .map(|field| self.step(field, cur.clone()))
                        .collect::<Option<Vec<_>>>()
                        .map(Val::Tuple),
                    TypedExprNode::Record(arms) => arms
                        .iter()
                        .map(|entry| {
                            Some((
                                entry.label.runtime_key(),
                                self.step(&entry.value, cur.clone())?,
                            ))
                        })
                        .collect::<Option<Vec<_>>>()
                        .map(Val::Record),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    }

    /// Return the final instruction and result extent, emitting result records if needed.
    /// Input paths and constants are not eligible results on their own: their ordinary conversion
    /// does not require a scalar program.
    fn root_of(&mut self, v: &Val) -> Option<(Slot, Extent)> {
        match v {
            // The program's result is its last instruction. A computed value equal to an earlier
            // one is that earlier slot (`Parser::emit`), so a prefix ending at it has no result.
            Val::Slot(slot, extent) if *slot as usize + 1 == self.instrs.len() => {
                Some((*slot, extent.clone()))
            }
            Val::Slot(..) => None,
            Val::Built(slot, extent) if *slot as usize + 1 == self.instrs.len() => {
                Some((*slot, extent.clone()))
            }
            Val::Built(..) => None,
            Val::Tuple(_) | Val::Record(_) | Val::Wrap(..) => self.output(v),
            Val::Read(..) | Val::Const(..) => None,
        }
    }

    /// `v` as a column of the result, with its extent. A variant is a `Wrap` of its payload's
    /// column, and a record ([`Parser::fields_of`]) is a `Record` of its fields' columns. Anything
    /// else is its own column: a computed one, a base value or `Unit` read from the input or held
    /// as a constant, or a union read from the input. A product with no field has no column, since
    /// nothing in it counts its rows.
    fn output(&mut self, v: &Val) -> Option<(Slot, Extent)> {
        if let Val::Built(slot, extent) = v {
            return Some((*slot, extent.clone()));
        }
        if let Val::Wrap(tag, payload, extent) = v {
            let (payload, _) = self.output(payload)?;
            let tag = tag.clone();
            return Some((self.emit(Instr::Wrap { tag, payload }), extent.clone()));
        }
        let mut fields: Vec<(SmolStr, Val)> = match Self::fields_of(v) {
            Some(fields) => fields.into_iter().collect(),
            None => return self.column(v).or_else(|| self.copied(v)),
        };
        if fields.is_empty() {
            return None;
        }
        // In name order, so that equal chains give equal programs.
        fields.sort_by(|(a, _), (b, _)| a.cmp(b));
        let mut named = Vec::with_capacity(fields.len());
        let mut extents = HashMap::with_capacity(fields.len());
        for (name, field) in fields {
            let (slot, extent) = self.output(&field)?;
            named.push((name.clone(), slot));
            extents.insert(name, extent);
        }
        Some((self.emit(Instr::Record(named)), Extent::Record(extents)))
    }
}

/// Whether a column of `extent` is one `eval` can read from: a base type, or a record or union of
/// them. An operation reads only a base column other than `Unit`, and a constructor copies a
/// `Unit` or union one.
fn is_plain(extent: &Extent) -> bool {
    match extent {
        Extent::Base(_) => true,
        Extent::Record(fields) => fields.values().all(is_plain),
        Extent::Union(arms) => arms.values().all(is_plain),
        _ => false,
    }
}

mod tree;
pub(crate) use tree::ValueTree;

#[cfg(test)]
pub(crate) fn fuse_value_prefix<'a>(
    chain: &'a [Expr],
    extent_of: &dyn Fn(&Type) -> Option<Extent>,
) -> Option<(Vec<&'a Expr>, Fused)> {
    ValueTree::default().prefix(chain, extent_of)
}

/// Return the longest prefix accepted by the scalar recognizer, or `None` if none is eligible.
/// `input` is the extent of each input value, and `extent_of` gives the extent of a type.
///
/// An eligible prefix ends at an operation, a product or a variant and meets [`Parser::ops`]'s
/// minimum count of two. See `src/ccl/design/optimization.md`, "Element-wise chains", for supported
/// forms and conversion boundaries.
pub fn fuse_prefix(
    chain: &[Expr],
    input: &Extent,
    extent_of: &dyn Fn(&Type) -> Option<Extent>,
) -> Option<Fused> {
    fuse(chain, input, extent_of, false)
}

/// [`fuse_prefix`] for a filter's predicate, which the `Filter` evaluates over its input's values.
/// A prefix of any number of operations is eligible. A prefix that reads a column of the input
/// with a view is the program of that one read.
pub fn fuse_predicate(
    chain: &[Expr],
    input: &Extent,
    extent_of: &dyn Fn(&Type) -> Option<Extent>,
) -> Option<Fused> {
    let fused = fuse(chain, input, extent_of, true)?;
    debug_assert!(
        fused.program.operands_have_views(input),
        "a filter predicate must read columns with views over {input}, got {}",
        fused.program
    );
    Some(fused)
}

fn fuse(
    chain: &[Expr],
    input: &Extent,
    extent_of: &dyn Fn(&Type) -> Option<Extent>,
    predicate: bool,
) -> Option<Fused> {
    if !is_plain(input) {
        return None;
    }
    parse_prefix(
        &mut Parser::new(extent_of),
        Val::Read(Vec::new(), input.clone()),
        chain,
        if predicate {
            Start::Predicate
        } else {
            Start::Column
        },
    )
}

enum Start {
    Column,
    Predicate,
    Value,
}

fn parse_prefix<'a>(
    parser: &mut Parser<'_, 'a>,
    mut cur: Val,
    chain: &'a [Expr],
    start: Start,
) -> Option<Fused> {
    let predicate = matches!(start, Start::Predicate);
    let starts_with_value = matches!(start, Start::Value);
    // A program computes its result, except that a predicate's program may be one read.
    let builds_its_result = |program: &ScalarProgram| {
        program.constructors_build_only_the_result()
            || predicate
                && matches!(program.instrs.last(), Some(Instr::Input { .. }))
                && program.constructors_are_placed()
    };
    // A predicate that reads one column with a view is the program of that one `Input`.
    let end = |parser: &mut Parser, v: &Val| match v {
        Val::Read(path, extent) if predicate && has_view(extent) => {
            Val::Slot(parser.input(path), extent.clone())
        }
        _ => v.clone(),
    };
    // The chosen prefix: how many elements it consumes, how many instructions it holds before
    // its output reads the fields of a product, and the value it ends at.
    let mut best: Option<(usize, usize, Val)> = None;
    for (k, e) in chain.iter().enumerate() {
        let next = if k == 0 && starts_with_value {
            cur
        } else if let Some(next) = parser.step(e, cur) {
            next
        } else {
            break;
        };
        if predicate || parser.ops >= 2 {
            // Probing a product output emits instructions that later elements must not read.
            // Discard them now and rebuild the output only for the chosen prefix.
            let len = parser.instrs.len();
            let root = end(parser, &next);
            // A `Case` that constructs is emitted while its element is read, not while the output
            // is probed, so a prefix whose output does not read it would hold an unread
            // constructor.
            if parser
                .root_of(&root)
                .is_some_and(|(_, extent)| !starts_with_value || has_view(&extent))
            {
                let probed = ScalarProgram {
                    instrs: std::mem::take(&mut parser.instrs),
                };
                if builds_its_result(&probed) {
                    best = Some((k + 1, len, next.clone()));
                }
                parser.instrs = probed.instrs;
            }
            parser.truncate(len);
        }
        cur = next;
    }
    let (consumed, len, root) = best?;
    // Instructions past the prefix belong to an element the parse then abandoned.
    parser.truncate(len);
    let root = end(parser, &root);
    let (_, codomain) = parser
        .root_of(&root)
        .expect("the root is read from the state it was chosen in");
    let program = ScalarProgram {
        instrs: std::mem::take(&mut parser.instrs),
    };
    debug_assert!(
        builds_its_result(&program),
        "a constructor is the last instruction or a field or payload of a later one, and no \
         operation reads one; got {program}"
    );
    Some(Fused {
        program,
        codomain,
        consumed,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::{ArithmeticKind, BinOpKind};

    use crate::interpreter::scalar_expr::tests::*;

    /// A program's result is its last instruction, so a computed value that shares an earlier
    /// slot is no result.
    #[test]
    fn a_computed_value_in_an_earlier_slot_is_no_result() {
        let no_types = |ty: &Type| panic!("no type is read, read {ty}");
        let mut parser = Parser::new(&no_types);
        let x = parser.emit(Instr::Input { path: Vec::new() });
        let one = parser.emit(Instr::Const(Value::int(1)));
        let add = InterpreterBinOp::from(BinOpKind::Arithmetic(ArithmeticKind::Add));
        let sum = parser.emit(Instr::Bin(add, x, one));
        assert!(parser.root_of(&Val::Slot(sum, int())).is_some());
        assert_eq!(
            parser.emit(Instr::Bin(add, x, one)),
            sum,
            "an equal operation shares"
        );
        let negated = parser.emit(Instr::Un(UnaryOpKind::Neg, sum));
        assert!(parser.root_of(&Val::Slot(sum, int())).is_none());
        assert!(parser.root_of(&Val::Slot(negated, int())).is_some());
    }

    #[test]
    fn an_operator_boundary_keeps_the_compiled_child() {
        let neg = |e| Expr::apply(e, Expr::builtin(Builtin::Neg));
        let child = neg(neg(Expr::var("x")));
        let boundary = Expr::apply(child, Expr::builtin(Builtin::Const));
        let mut plans = ValueTree::default();
        let extent = |_: &Type| Some(int());
        assert!(
            plans
                .prefix(std::slice::from_ref(&boundary), &extent)
                .is_none()
        );
        let TypedExprNode::Apply { argument, .. } = &boundary.node else {
            unreachable!()
        };
        let (expr, Some((_, fused))) = plans.ready.pop().unwrap() else {
            panic!("missing child program")
        };
        assert_eq!(expr.node_id(), argument.node_id());
        assert_eq!(
            fused.program.eval(&Tile::from_ints(vec![7])),
            Tile::from_ints(vec![7])
        );
    }

    #[test]
    fn a_union_comparison_supplies_one_input_to_its_enclosing_negations() {
        let pair = Expr::tuple(vec![Expr::var("a"), Expr::var("b")]);
        let mut tree = Expr::apply(
            pair,
            binop(BinOpKind::Compare(crate::ccl::CompareKind::Equals)),
        )
        .with_ty(Type::Base(BaseType::Bool));
        let eq = tree.node_id();
        for _ in 0..128 {
            tree = Expr::apply(tree, Expr::builtin(Builtin::NotFn));
        }
        let mut plans = ValueTree::default();
        let extent = |ty: &Type| {
            if *ty == Type::Base(BaseType::Bool) {
                Some(Extent::Base(BaseType::Bool))
            } else {
                Some(option_extent())
            }
        };
        let (inputs, fused) = plans.prefix(std::slice::from_ref(&tree), &extent).unwrap();
        assert_eq!(plans.ready.len(), 1);
        assert_eq!(inputs.len(), 1);
        assert_eq!(inputs[0].node_id(), eq);
        assert_eq!(fused.program.instrs.len(), 129);
        assert_eq!(plans.ready[0].0.node_id(), eq);
    }

    #[test]
    fn separate_child_programs_rebase_their_slots_and_share_a_constant() {
        use crate::ccl::Lit;
        let scale = |name| {
            let pair = Expr::tuple(vec![Expr::var(name), Expr::lit(Lit::int(2))]);
            let mul = Expr::apply(pair, binop(BinOpKind::Arithmetic(ArithmeticKind::Mul)));
            Expr::apply(mul, Expr::builtin(Builtin::Neg))
        };
        let pair = Expr::tuple(vec![scale("x"), scale("y")]);
        let boundary = Expr::apply(pair, Expr::builtin(Builtin::Const));
        let mut tree = ValueTree::default();
        assert!(
            tree.prefix(std::slice::from_ref(&boundary), &|_| Some(int()))
                .is_none()
        );
        assert_eq!(tree.ready.len(), 2);
        for ((_, program), n) in tree.ready.into_iter().zip([3, 5]) {
            let (inputs, fused) = program.unwrap();
            assert_eq!(inputs.len(), 1);
            assert_eq!(
                fused.program.eval(&Tile::from_ints(vec![n])),
                Tile::from_ints(vec![-2 * n])
            );
        }
    }
}
