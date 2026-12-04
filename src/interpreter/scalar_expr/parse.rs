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

struct Parser<'t> {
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
    /// alone is taken.
    ops: usize,
    /// How many `Tag` arms the parse opened, which numbers their payload placeholders.
    placeholders: usize,
    /// The value of each `let` variable in scope, innermost last ([`Parser::step`]).
    lets: Vec<(Name, Val)>,
    /// Each value computed outside the chain that the chain reads, `𝑒` in `𝑒 ▷ const`, with the
    /// extent of its values, in the order first read. The parse reads value `𝑘` as the input path
    /// `[OUTSIDE, o𝑘]` ([`Parser::outside`]), which [`fuse_prefix`] moves to where the program's
    /// input holds it.
    outside: Vec<(Expr, Extent)>,
    /// The second item of the pair the last parse ended at, a two-arm `zip` or a pair of values,
    /// which an `and` or `or` read next takes as its right operand ([`Parser::short_circuit`]).
    /// [`Parser::step`] and [`Parser::value_of`] take it as they begin, so it holds only for the
    /// parse right after the pair.
    right_arm: Option<RightArm>,
    /// The fewest instructions the parse has held since [`fuse_prefix`] last set it: a
    /// short-circuit `and` or `or` discards the instructions of its right operand
    /// ([`Parser::short_circuit`]).
    fewest: usize,
}

/// The second item of a pair, as [`Parser::short_circuit`] outlines it.
struct RightArm {
    /// The instructions its parse emitted.
    instrs: std::ops::Range<usize>,
    /// The slots of the value a `zip` read its arms from. Every row computes them before the
    /// pair, so the right operand reads them as captures. A pair of values reads no such value.
    input: Vec<Slot>,
}

/// The first field of the input path a parse reads an outside value at ([`Parser::outside`]). A
/// name no CHL field takes.
const OUTSIDE: &str = "~outside";

/// The field the program's input holds outside value `k` in.
fn outside_field(k: usize) -> SmolStr {
    SmolStr::new(format!("o{k}"))
}

/// Whether `e` reads the variable `name`.
fn mentions(e: &Expr, name: &Name) -> bool {
    matches!(&e.node, TypedExprNode::Var(n) if n == name) || e.any_child(|c| mentions(c, name))
}

/// The outside value an input `path` reads, when it reads one ([`Parser::outside`]).
fn outside_index(path: &[SmolStr]) -> Option<usize> {
    match path {
        [first, field, ..] if first == OUTSIDE => field.strip_prefix('o')?.parse().ok(),
        _ => None,
    }
}

impl<'t> Parser<'t> {
    /// A parser that has read nothing.
    fn new(extent_of: &'t dyn Fn(&Type) -> Option<Extent>) -> Self {
        Parser {
            extent_of,
            instrs: Vec::new(),
            slots: HashMap::new(),
            ops: 0,
            placeholders: 0,
            lets: Vec::new(),
            outside: Vec::new(),
            right_arm: None,
            fewest: 0,
        }
    }

    /// `e`, an expression with no input, as a value of the program: a literal is a constant, a
    /// tuple or record of values is a product, a `let` binds its value, and an operation the chain
    /// parse reads, applied to a value, is that operation. Any other expression, a variable bound
    /// outside or an aggregate, is computed outside the program and read as one more input
    /// ([`Parser::outside`]), and so is an expression whose parse fails part way, whose
    /// instructions and outside values are discarded.
    fn value(&mut self, e: &Expr) -> Option<Val> {
        let (instrs, outside, ops) = (self.instrs.len(), self.outside.len(), self.ops);
        if let Some(value) = self.value_of(e) {
            return Some(value);
        }
        self.truncate(instrs);
        self.outside.truncate(outside);
        self.ops = ops;
        self.right_arm = None;
        self.outside(e)
    }

    /// [`Parser::value`] of `e` when the program computes it, or `None`.
    fn value_of(&mut self, e: &Expr) -> Option<Val> {
        self.right_arm = None;
        match &e.node {
            TypedExprNode::Lit(_) => {
                let value = expr_to_value(e).ok()?;
                let extent = match value_extent(&value) {
                    Some(extent) => extent,
                    None => (self.extent_of)(&e.ty)?,
                };
                Self::constant(value, extent)
            }
            // A pair's second element is the right operand of an `and` or `or` applied to it, as
            // a two-arm `zip`'s second arm is ([`Parser::short_circuit`]).
            TypedExprNode::Tuple(elems) => {
                let mut items = Vec::with_capacity(elems.len());
                let mut start = 0;
                for (i, elem) in elems.iter().enumerate() {
                    if i == 1 {
                        start = self.instrs.len();
                    }
                    items.push(self.value(elem)?);
                }
                self.right_arm = (elems.len() == 2).then(|| RightArm {
                    instrs: start..self.instrs.len(),
                    input: Vec::new(),
                });
                Some(Val::Tuple(items))
            }
            TypedExprNode::Record(entries) => {
                let record = entries
                    .iter()
                    .map(|entry| Some((entry.label.runtime_key(), self.value(&entry.value)?)))
                    .collect::<Option<Vec<_>>>()
                    .map(Val::Record);
                self.right_arm = None;
                record
            }
            TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } => {
                let bound = self.value(bound_expr)?;
                self.lets.push((binding.name.clone(), bound));
                let value = self.value(body);
                self.lets.pop();
                value
            }
            TypedExprNode::Var(name) => self
                .lets
                .iter()
                .rev()
                .find(|(bound, _)| bound == name)
                .map(|(_, value)| value.clone()),
            TypedExprNode::Apply { argument, function } => {
                let argument = self.value(argument)?;
                self.step(function, argument)
            }
            _ => None,
        }
    }

    /// `𝑒`, a value computed outside the chain, at every position: a read of the field the
    /// program's input will hold it in. Equal values are one field. `None` for a value that is
    /// not a column `eval` reads ([`is_plain`]), such as a collection.
    fn outside(&mut self, e: &Expr) -> Option<Val> {
        let extent = (self.extent_of)(&e.ty)?;
        // A value reading a `let` the program binds is no value outside it: conversion converts
        // an outside value where the program stands, outside that `let`.
        if !is_plain(&extent) || self.lets.iter().any(|(name, _)| mentions(e, name)) {
            return None;
        }
        let k = match self.outside.iter().position(|(o, _)| o == e) {
            Some(k) => k,
            None => {
                self.outside.push((
                    crate::ccl::Duplicate::clone_preserving_ids(e),
                    extent.clone(),
                ));
                self.outside.len() - 1
            }
        };
        Some(Val::Read(
            vec![SmolStr::new(OUTSIDE), outside_field(k)],
            extent,
        ))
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
        self.fewest = self.fewest.min(len);
        self.instrs.truncate(len);
        self.slots.retain(|_, slot| (*slot as usize) < len);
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
        let Val::Tuple(items) = cur else { return None };
        let [a, b] = items.as_slice() else {
            return None;
        };
        let (slot, extent) = self.operation(op, a, b)?;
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
            let ((a, left), (b, _)) = (self.column(a)?, self.column(b)?);
            return Some((
                self.emit(Instr::Bin(op, a, b)),
                binop_output_extent(op, &left),
            ));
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

    /// Extend an input field path. Projections of computed products are not recognized here;
    /// any such projection left after simplification ends the prefix.
    fn project(v: Val, key: &ProjKey) -> Option<Val> {
        let Val::Read(mut path, extent) = v else {
            return None;
        };
        let name = match key {
            ProjKey::Index(i) => tuple_field(*i),
            ProjKey::Field(name) => name.runtime_key(),
        };
        let field = extent.record_fields()?.get(&name)?.clone();
        path.push(name);
        Some(Val::Read(path, field))
    }

    /// Read `e` as a function applied to `cur`.
    fn step(&mut self, e: &Expr, cur: Val) -> Option<Val> {
        let right_arm = self.right_arm.take();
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
            TypedExprNode::Builtin(Builtin::Id) => {
                self.right_arm = right_arm;
                Some(cur)
            }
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
            TypedExprNode::Var(name) => self
                .lets
                .iter()
                .rev()
                .find(|(bound, _)| bound == name)
                .map(|(_, value)| value.clone()),
            TypedExprNode::Proj(key) => Self::project(cur, key),
            TypedExprNode::Builtin(Builtin::BinOp(op)) => {
                let op: InterpreterBinOp = (*op).into();
                match (op, right_arm) {
                    (
                        InterpreterBinOp::BoolLogic(logic @ (LogicKind::And | LogicKind::Or)),
                        Some(arm),
                    ) => self.short_circuit(logic, &cur, &arm),
                    _ => self.pair_operation(op, &cur),
                }
            }
            TypedExprNode::Builtin(Builtin::Primitive(p)) => {
                let result = (self.extent_of)(&e.ty.codomain()?)?;
                self.primitive(*p, result, &cur)
            }
            TypedExprNode::Builtin(b @ (Builtin::Neg | Builtin::NotFn | Builtin::IntToUint)) => {
                let (a, operand) = self.column(&cur)?;
                let op = match b {
                    Builtin::Neg => UnaryOpKind::Neg,
                    Builtin::NotFn => UnaryOpKind::Not,
                    _ => UnaryOpKind::IntToUint,
                };
                let extent = op.output_extent(&operand);
                Some(Val::Slot(self.emit(Instr::Un(op, a)), extent))
            }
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
                // node's codomain. Any other `𝑒 ▷ const` is computed outside the chain and read
                // as one more input ([`Parser::outside`]).
                TypedExprNode::Builtin(Builtin::Const) => {
                    let Ok(value) = expr_to_value(argument) else {
                        return self.outside(argument);
                    };
                    let extent = match value_extent(&value) {
                        Some(extent) => extent,
                        None => (self.extent_of)(&e.ty.codomain()?)?,
                    };
                    Self::constant(value, extent)
                }
                // Every arm is a function of the value the zip is applied to.
                TypedExprNode::Builtin(Builtin::Zip) => match &argument.node {
                    TypedExprNode::Tuple(arms) => {
                        let mut items = Vec::with_capacity(arms.len());
                        let mut start = 0;
                        for (i, arm) in arms.iter().enumerate() {
                            if i == 1 {
                                start = self.instrs.len();
                            }
                            items.push(self.step(arm, cur.clone())?);
                        }
                        self.right_arm = (arms.len() == 2).then(|| {
                            let mut input = Vec::new();
                            cur.available_slots(&mut input);
                            RightArm {
                                instrs: start..self.instrs.len(),
                                input,
                            }
                        });
                        Some(Val::Tuple(items))
                    }
                    TypedExprNode::Record(arms) => {
                        let record = arms
                            .iter()
                            .map(|entry| {
                                Some((
                                    entry.label.runtime_key(),
                                    self.step(&entry.value, cur.clone())?,
                                ))
                            })
                            .collect::<Option<Vec<_>>>()
                            .map(Val::Record);
                        self.right_arm = None;
                        record
                    }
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
    if !is_plain(input) {
        return None;
    }
    let mut parser = Parser::new(extent_of);
    let mut cur = Val::Read(Vec::new(), input.clone());
    // The chosen prefix: how many elements it consumes, how many instructions it holds before
    // its output reads the fields of a product, and the value it ends at.
    let mut best: Option<(usize, usize, Val)> = None;
    for (k, e) in chain.iter().enumerate() {
        parser.fewest = parser.instrs.len();
        let Some(next) = parser.step(e, cur.clone()) else {
            break;
        };
        cur = next;
        // A short-circuit `and` or `or` after a pair discards the instructions of the pair's right
        // item, so a prefix ending at the pair no longer has its result.
        if best
            .as_ref()
            .is_some_and(|(_, len, _)| *len > parser.fewest)
        {
            best = None;
        }
        if parser.ops >= 2 {
            // Probing a product output emits instructions that later elements must not read.
            // Discard them now and rebuild the output only for the chosen prefix.
            let len = parser.instrs.len();
            // A `Case` that constructs is emitted while its element is read, not while the output
            // is probed, so a prefix whose output does not read it would hold an unread
            // constructor.
            if parser.root_of(&cur).is_some() {
                let probed = ScalarProgram {
                    instrs: std::mem::take(&mut parser.instrs),
                };
                if probed.constructors_build_only_the_result() {
                    best = Some((k + 1, len, cur.clone()));
                }
                parser.instrs = probed.instrs;
            }
            parser.truncate(len);
        }
    }
    let (consumed, len, root) = best?;
    // Instructions past the prefix belong to an element the parse then abandoned.
    parser.truncate(len);
    let (_, codomain) = parser
        .root_of(&root)
        .expect("the root is read from the state it was chosen in");
    let (instrs, outside, domain) =
        place_outside_values(parser.instrs, parser.outside, Some(input));
    let program = ScalarProgram { instrs };
    debug_assert!(
        program.constructors_build_only_the_result(),
        "a constructor is the last instruction or a field or payload of a later one, and no \
         operation reads one; got {program}"
    );
    debug_assert!(
        program.operands_have_views(&domain),
        "an operation reads only a column with a view, over {domain}; got {program}"
    );
    Some(Fused {
        program,
        domain,
        codomain,
        consumed,
        outside,
    })
}

/// Lay out the input of a program whose `instrs` read the `outside` values the parse met at
/// [`OUTSIDE`] paths, numbered in the order first read.
///
/// A chain's program, over values of `input`, reads the record `{_0: 𝑥, _1: {o0: 𝑒₀, …}}` of the
/// chain's input value `𝑥` and the outside values: the record `MapResultToConst` builds when it
/// pairs a row with a constant on its right. One that reads no outside value keeps `input` as it
/// is. An expression's program, with no input ([`fuse_root`]), reads the record `{o0: 𝑒₀, …}`,
/// or the unit value when it reads no outside value.
///
/// Returns the instructions reading that record, the outside values it holds, and its extent. An
/// outside value the parse met only in elements past the prefix is not read, so it is dropped.
fn place_outside_values(
    mut instrs: Vec<Instr>,
    outside: Vec<(Expr, Extent)>,
    input: Option<&Extent>,
) -> (Vec<Instr>, Vec<Expr>, Extent) {
    let mut read: Vec<usize> = Vec::new();
    for instr in &instrs {
        if let Instr::Input { path } = instr
            && let Some(k) = outside_index(path)
            && !read.contains(&k)
        {
            read.push(k);
        }
    }
    if read.is_empty()
        && let Some(input) = input
    {
        return (instrs, Vec::new(), input.clone());
    }
    let (row, values) = (tuple_field(0), tuple_field(1));
    for instr in &mut instrs {
        let Instr::Input { path } = instr else {
            continue;
        };
        *path = match outside_index(path) {
            Some(k) => {
                let placed = read.iter().position(|&r| r == k).expect("collected above");
                input
                    .map(|_| values.clone())
                    .into_iter()
                    .chain([outside_field(placed)])
                    .chain(path[2..].iter().cloned())
                    .collect()
            }
            None => std::iter::once(row.clone())
                .chain(path.iter().cloned())
                .collect(),
        };
    }
    let mut outside: Vec<Option<(Expr, Extent)>> = outside.into_iter().map(Some).collect();
    let mut extents = HashMap::with_capacity(read.len());
    let mut kept = Vec::with_capacity(read.len());
    for (placed, &k) in read.iter().enumerate() {
        let (e, extent) = outside[k].take().expect("each value is placed once");
        extents.insert(outside_field(placed), extent);
        kept.push(e);
    }
    let domain = match input {
        Some(input) => Extent::Record(HashMap::from([
            (row, input.clone()),
            (values, Extent::Record(extents)),
        ])),
        None if kept.is_empty() => Extent::Base(BaseType::Unit),
        None => Extent::Record(extents),
    };
    (instrs, kept, domain)
}

/// `e`, an expression converted with no input, as one program over the values computed outside
/// it ([`Parser::value`]), or `None` unless it computes a base value with two or more operations.
/// The program's input is one row: the record `{o0: 𝑒₀, …}` of those values, or the unit value
/// when there is none. See `src/ccl/design/optimization.md`, "Expressions with no input".
pub fn fuse_root(e: &Expr, extent_of: &dyn Fn(&Type) -> Option<Extent>) -> Option<Fused> {
    let mut parser = Parser::new(extent_of);
    let value = parser.value_of(e)?;
    if parser.ops < 2 || !matches!(value, Val::Slot(_, Extent::Base(_))) {
        return None;
    }
    let (_, codomain) = parser.root_of(&value)?;
    let (instrs, outside, domain) = place_outside_values(parser.instrs, parser.outside, None);
    let program = ScalarProgram { instrs };
    debug_assert!(
        program.operands_have_views(&domain),
        "an operation reads only a column with a view, over {domain}; got {program}"
    );
    Some(Fused {
        program,
        domain,
        codomain,
        consumed: 1,
        outside,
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

    /// The program's input holds the outside values it reads, renumbered in the order first
    /// read, beside the chain's row; one the parse met only past the prefix is dropped.
    #[test]
    fn outside_values_are_placed_beside_the_row() {
        let outside_path = |k: usize| vec![SmolStr::new(OUTSIDE), outside_field(k)];
        let add = InterpreterBinOp::from(BinOpKind::Arithmetic(ArithmeticKind::Add));
        let instrs = vec![
            Instr::Input { path: Vec::new() },
            Instr::Input {
                path: outside_path(1),
            },
            Instr::Bin(add, 0, 1),
        ];
        let outside = vec![(Expr::var("a"), int()), (Expr::var("b"), int())];
        let (instrs, kept, domain) = place_outside_values(instrs, outside, Some(&int()));
        assert_eq!(
            instrs[..2],
            [
                Instr::Input {
                    path: vec![tuple_field(0)]
                },
                Instr::Input {
                    path: vec![tuple_field(1), outside_field(0)]
                },
            ]
        );
        assert_eq!(kept, vec![Expr::var("b")]);
        assert_eq!(
            domain,
            Extent::Record(HashMap::from([
                (tuple_field(0), int()),
                (
                    tuple_field(1),
                    Extent::Record(HashMap::from([(outside_field(0), int())]))
                ),
            ]))
        );
    }
}
