//! A transaction keeps a **delta** of each map variable it writes by key, in place of the map:
//! the snapshot it read, the map a whole write replaced the snapshot with, and the keyed writes
//! since. See `src/ccl/design/mutability.md`, "A keyed write commits its delta".
//!
//! [`keep_deltas`] rewrites a `with begin():` block before `transact_phase::build_writer` walks
//! it. For each such variable `m`, the walk holds four **parts** of `m` under names of their own
//! ([`DeltaVars`]):
//!
//! - `snapshot`, a map: the value of `m` the transaction read. Nothing writes it.
//! - `base`, a map: the map a lookup falls back to. It is the snapshot until a whole write
//!   `m := 𝑒` runs, and `𝑒` after.
//! - `over`, a tap `` {`fired{𝑀} | `idle} ``: `` `idle `` until a whole write `m := 𝑒` runs, and
//!   `` `fired(𝑒) `` after.
//! - `puts`, a map: the keyed writes since the snapshot or the last whole write, in first-write
//!   order, each key at the value of its last write. It starts empty.
//!
//! The rewrite is:
//!
//! - `m := (m, 𝑘, 𝑣) ▷ insert`, a keyed write `m[𝑘] := 𝑣` as `mut_elim::prepare_mutable_writes`
//!   left it, becomes `puts := (puts, 𝑘, 𝑣) ▷ insert`.
//! - Any other write `m := 𝑒` becomes
//!   ``over := `fired(𝑒); base := 𝑒; puts := empty_map_value``.
//! - `(m, 𝑘) ▷ lookup?` becomes a lookup in `puts` that falls back to a lookup in `base`. Where
//!   no write to `m` can precede the lookup, `puts` is empty, and the lookup becomes
//!   `(base, 𝑘) ▷ lookup?` alone.
//!
//! Each write to `m` is then followed by `m := (snapshot, over, puts) ▷ map_patch`, the whole
//! value, which a whole read of `m` later in the block reads. That write also records the
//! path `m` is written on. The decision states `m`'s write as the same application of the
//! parts at the end of the block ([`DeltaVars::decided`]), which op-conversion commits as
//! its `over` and `puts` operands.

use std::collections::HashSet;

use crate::ccl::ccl_utils::{tag_test, tap_fired, tap_idle, unit_expr};
use crate::ccl::mut_elim::{binding, tvar};
use crate::ccl::{
    BaseType, Branch, Builtin, Duplicate, Expr, Lit, Name, Occurrence, Type, TypedExprNode, V_SOME,
    provenance,
};

/// A map variable a transaction keeps a delta of, and the names the writer walk holds its four
/// parts under ([module docs](self)).
pub(crate) struct DeltaVars {
    /// The variable.
    pub(crate) var: Name,
    /// The variable's value type, a map.
    map_ty: Type,
    puts_ty: Type,
    /// The snapshot the transaction read.
    pub(crate) snapshot: Name,
    /// The map a lookup falls back to.
    base: Name,
    /// `` `fired `` of the map a whole write replaced the snapshot with, else `` `idle ``.
    pub(crate) over: Name,
    /// The keyed writes since the snapshot or the last whole write.
    pub(crate) puts: Name,
}

/// Even when the cell holds every index of an array, its writes cover only a subset.
/// Iterating the array domain would read unwritten indices from the delta.
pub(crate) fn puts_type(map: &Type) -> Type {
    if !map.is_witness_indexed() {
        Type::map_of(
            map.domain().expect("a full map has a domain"),
            map.codomain().expect("a full map has a codomain"),
        )
    } else {
        map.clone()
    }
}

impl DeltaVars {
    fn new(var: &Name, map_ty: &Type) -> Self {
        DeltaVars {
            var: var.clone(),
            map_ty: map_ty.clone(),
            puts_ty: puts_type(map_ty),
            snapshot: Name::fresh_like(var),
            base: Name::fresh_like(var),
            over: Name::fresh_like(var),
            puts: Name::fresh_like(var),
        }
    }

    /// The parts the writer walk declares, with their value types. The snapshot is not one:
    /// nothing writes it.
    pub(crate) fn parts(&self) -> [(Name, Type); 3] {
        [
            (self.base.clone(), self.map_ty.clone()),
            (self.over.clone(), self.over_ty()),
            (self.puts.clone(), self.puts_ty.clone()),
        ]
    }

    /// What each name holds before the block's first statement: the base is the snapshot,
    /// nothing has overwritten it, and nothing is put.
    pub(crate) fn initial(&self, snapshot: &Expr) -> [(Name, Expr); 4] {
        [
            (self.snapshot.clone(), snapshot.duplicate()),
            (self.base.clone(), snapshot.duplicate()),
            (self.over.clone(), tap_idle(self.map_ty.clone())),
            (self.puts.clone(), self.no_puts()),
        ]
    }

    fn over_ty(&self) -> Type {
        crate::ccl::ccl_utils::tap_variant_ty(self.map_ty.clone())
    }

    fn no_puts(&self) -> Expr {
        Expr::builtin(Builtin::EmptyMapValue).with_ty(self.puts_ty.clone())
    }

    /// `(snapshot, over, puts) ▷ map_patch`: the variable's whole value, from what each part
    /// holds.
    fn patched(&self, snapshot: Expr, over: Expr, puts: Expr) -> Expr {
        let arg_ty = Type::Tuple(vec![
            self.map_ty.clone(),
            self.over_ty(),
            self.puts_ty.clone(),
        ]);
        let arg = Expr::tuple(vec![snapshot, over, puts]).with_ty(arg_ty.clone());
        let patch =
            Expr::builtin(Builtin::MapPatch).with_ty(Type::fun(arg_ty, self.map_ty.clone()));
        Expr::apply(arg, patch).with_ty(self.map_ty.clone())
    }

    /// The variable's write in a decision, from what `[snapshot, over, puts]` hold where the
    /// block ends: their patch, which fires on every path. Where `fire`, the path the variable
    /// is written on, does not hold, `over` is `` `idle `` and `puts` is empty, so the patch is
    /// the snapshot and the delta is empty. The commit engine stores no change for an empty
    /// delta, so the variable's changelog holds a change exactly where `fire` holds.
    ///
    /// Firing on every path keeps the write at one shape that op-conversion reads its parts
    /// from (`src/ccl/design/mutability.md`, "A keyed write commits its delta").
    pub(crate) fn decided(&self, fire: Expr, [snapshot, over, puts]: [Expr; 3]) -> Expr {
        let gated = |part: Expr, otherwise: Expr| match &fire.node {
            TypedExprNode::Lit(Lit::Bool(true)) => part,
            _ => {
                let ty = part.ty.clone();
                Expr::new(TypedExprNode::Case {
                    scrutinee: None,
                    branches: vec![
                        Branch {
                            pattern: None,
                            guard: fire.duplicate(),
                            body: part,
                        },
                        Branch {
                            pattern: None,
                            guard: Expr::lit(Lit::Bool(true)).with_ty(Type::Base(BaseType::Bool)),
                            body: otherwise,
                        },
                    ],
                    refuted: Vec::new(),
                })
                .with_ty(ty)
            }
        };
        self.patched(
            snapshot,
            gated(over, tap_idle(self.map_ty.clone())),
            gated(puts, self.no_puts()),
        )
    }

    /// [`patched`](Self::patched) over the parts' names.
    fn patched_here(&self) -> Expr {
        self.patched(
            tvar(&self.snapshot, self.map_ty.clone()),
            tvar(&self.over, self.over_ty()),
            tvar(&self.puts, self.puts_ty.clone()),
        )
    }
}

/// Rewrite `block` to keep a delta of each of `candidates` that it writes by key, and return the
/// rewritten block with those variables' parts. A candidate is a variable the block reads and
/// writes, with its value type.
pub(crate) fn keep_deltas(block: Expr, candidates: &[(Name, Type)]) -> (Expr, Vec<DeltaVars>) {
    let mut keyed = HashSet::new();
    collect_keyed_writes(&block, &mut keyed);
    let deltas: Vec<DeltaVars> = candidates
        .iter()
        .filter(|(name, _)| keyed.contains(name))
        .map(|(name, ty)| DeltaVars::new(name, ty))
        .collect();
    if deltas.is_empty() {
        return (block, deltas);
    }
    let block = rewrite(block, &deltas, &HashSet::new());
    (block, deltas)
}

/// The variables `expr` writes by key: `m := (m, 𝑘, 𝑣) ▷ insert`.
fn collect_keyed_writes(expr: &Expr, out: &mut HashSet<Name>) {
    if let TypedExprNode::MutWrite { place, value } = &expr.node
        && inserts_into(&place.root, value)
    {
        out.insert(place.root.clone());
    }
    expr.walk_children(&mut |c| collect_keyed_writes(c, out));
}

/// A projected write can bind a borrowed key or value before inserting it.
fn inserts_into(name: &Name, value: &Expr) -> bool {
    let mut insert = value;
    let mut root = name;
    while let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = &insert.node
    {
        // A path through an entry binds the collection once to read its other fields.
        if matches!(&bound_expr.node, TypedExprNode::Var(n) if n == root) {
            root = &binding.name;
        }
        insert = body;
    }
    let TypedExprNode::Apply { argument, function } = &insert.node else {
        return false;
    };
    let TypedExprNode::Tuple(operands) = &argument.node else {
        return false;
    };
    matches!(function.node, TypedExprNode::Builtin(Builtin::Insert))
        && matches!(operands.as_slice(), [map, _, _] if matches!(&map.node, TypedExprNode::Var(m) if m == root || m == name))
}

/// Keep the bindings of borrowed operands and insert into the sparse set of writes.
fn retarget_insert(mut value: Expr, d: &DeltaVars) -> Expr {
    match &mut value.node {
        TypedExprNode::Let { body, .. } => {
            let inner = std::mem::replace(body.as_mut(), unit_expr());
            **body = retarget_insert(inner, d);
            value.ty = d.puts_ty.clone();
            value
        }
        TypedExprNode::Apply { argument, .. } => {
            let TypedExprNode::Tuple(operands) = &mut argument.node else {
                unreachable!("an insert takes the map, key and written value")
            };
            let written = operands.pop().expect("an insert has a value");
            let key = operands.pop().expect("an insert has a key");
            crate::ccl::mut_elim::insert_at_key(tvar(&d.puts, d.puts_ty.clone()), key, written)
        }
        _ => unreachable!("a keyed write ends in an insert"),
    }
}

/// The key of `expr` where it is `(m, 𝑘) ▷ lookup?` for a variable `m` of `deltas`, with that
/// variable's parts.
fn delta_lookup<'a, 'd>(
    expr: &'a Expr,
    deltas: &'d [DeltaVars],
) -> Option<(&'d DeltaVars, &'a Expr)> {
    let TypedExprNode::Apply { argument, function } = &expr.node else {
        return None;
    };
    if !matches!(
        function.node,
        TypedExprNode::Builtin(Builtin::LookupChecked)
    ) {
        return None;
    }
    let TypedExprNode::Tuple(operands) = &argument.node else {
        return None;
    };
    let [map, key] = operands.as_slice() else {
        return None;
    };
    let TypedExprNode::Var(m) = &map.node else {
        return None;
    };
    deltas.iter().find(|d| d.var == *m).map(|d| (d, key))
}

/// The variables of `deltas` that `expr` writes, anywhere in it.
fn written_in(expr: &Expr, deltas: &[DeltaVars], out: &mut HashSet<Name>) {
    if let TypedExprNode::MutWrite { place, .. } = &expr.node
        && deltas.iter().any(|d| d.var == place.root)
    {
        out.insert(place.root.clone());
    }
    expr.walk_children(&mut |c| written_in(c, deltas, out));
}

/// `written` with the variables of `deltas` that `expr` writes.
fn and_written_in(written: &HashSet<Name>, expr: &Expr, deltas: &[DeltaVars]) -> HashSet<Name> {
    let mut out = written.clone();
    written_in(expr, deltas, &mut out);
    out
}

/// Rewrite `expr`, where `written` holds each variable of `deltas` that a write may have reached
/// before `expr` is evaluated. A lookup in a variable outside `written` reads `base` alone: no
/// keyed write precedes it, so `puts` is empty on every path to it.
///
/// `written` is exact only where evaluation order is the tree's order: a statement's effect
/// before its rest, a `let`'s value before its body, and a `Case`'s scrutinee and guards before
/// the one body that runs. Every other node takes every write inside it as preceding each of its
/// children, and a lambda takes every variable of `deltas` as written, since it runs where it is
/// applied.
fn rewrite(mut expr: Expr, deltas: &[DeltaVars], written: &HashSet<Name>) -> Expr {
    if let Some((d, key)) = delta_lookup(&expr, deltas) {
        let key = rewrite(key.duplicate(), deltas, written);
        return match written.contains(&d.var) {
            true => fall_back_lookup(&expr, d, key),
            false => base_lookup(&expr, d, key),
        };
    }
    if let TypedExprNode::ExprStmt { expr: effect, .. } = &expr.node
        && let TypedExprNode::MutWrite { place, .. } = &effect.node
        && let Some(d) = deltas.iter().find(|d| d.var == place.root)
    {
        let id = effect.node_id();
        let _g = provenance::enter(id, "transact.map_delta", provenance::Nature::Expansion);
        let TypedExprNode::ExprStmt { expr: effect, body } = expr.node else {
            unreachable!("matched a statement")
        };
        let TypedExprNode::MutWrite { place, value, .. } = effect.node else {
            unreachable!("matched a write")
        };
        let mut after = and_written_in(written, &value, deltas);
        after.insert(d.var.clone());
        let body = rewrite(*body, deltas, &after);
        // The whole value after the write, which a later whole read of the variable reads.
        let whole = Expr::expr_stmt(
            Expr::mut_write_place(place, d.patched_here()).with_ty(unit_ty()),
            body,
        );
        let value = *value;
        if inserts_into(&d.var, &value) {
            let puts = retarget_insert(value, d);
            return statement(&d.puts, rewrite(puts, deltas, written), whole);
        }
        let value = rewrite(value, deltas, written);
        let replaced = Name::fresh_like(&d.var);
        let read = tvar(&replaced, d.map_ty.clone());
        let rest = statement(
            &d.over,
            tap_fired(read.duplicate(), d.map_ty.clone()),
            statement(&d.base, read, statement(&d.puts, d.no_puts(), whole)),
        );
        let ty = rest.ty.clone();
        return Expr::let_in(binding(replaced, d.map_ty.clone()), value, rest).with_ty(ty);
    }
    // The writer walk reads a write only as a statement's effect, which is where the arm above
    // rewrites one. A write elsewhere would reach the walk unrewritten, leaving its key out of
    // the delta the decision commits.
    if let TypedExprNode::MutWrite { place, .. } = &expr.node {
        assert!(
            deltas.iter().all(|d| d.var != place.root),
            "map_delta: a write to `{}`, which the block keeps a delta of, is not a \
             statement's effect",
            place.root
        );
    }
    let go = |c: &mut Expr, written: &HashSet<Name>| {
        let taken = std::mem::replace(c, unit_expr());
        *c = rewrite(taken, deltas, written);
    };
    match &mut expr.node {
        TypedExprNode::ExprStmt { expr: first, body } => {
            let after = and_written_in(written, first, deltas);
            go(first, written);
            go(body, &after);
        }
        TypedExprNode::Let {
            bound_expr, body, ..
        } => {
            let after = and_written_in(written, bound_expr, deltas);
            go(bound_expr, written);
            go(body, &after);
        }
        TypedExprNode::Case {
            scrutinee,
            branches,
            ..
        } => {
            let mut tested = written.clone();
            if let Some(scrutinee) = scrutinee {
                written_in(scrutinee, deltas, &mut tested);
                go(scrutinee, written);
            }
            for branch in branches.iter() {
                written_in(&branch.guard, deltas, &mut tested);
            }
            for branch in branches.iter_mut() {
                go(&mut branch.guard, &tested);
                go(&mut branch.body, &tested);
            }
        }
        TypedExprNode::Lambda { .. } => {
            let all: HashSet<Name> = deltas.iter().map(|d| d.var.clone()).collect();
            expr.walk_children_mut(&mut |c: &mut Expr| go(c, &all));
        }
        _ => {
            let around = and_written_in(written, &expr, deltas);
            expr.walk_children_mut(&mut |c: &mut Expr| go(c, &around));
        }
    }
    expr
}

/// The argument of `application`, which is an application.
fn argument_of(application: &Expr) -> &Expr {
    let TypedExprNode::Apply { argument, .. } = &application.node else {
        unreachable!("matched an application")
    };
    argument
}

fn unit_ty() -> Type {
    Type::Base(BaseType::Unit)
}

/// `name := value` ahead of `rest`.
fn statement(name: &Name, value: Expr, rest: Expr) -> Expr {
    Expr::expr_stmt(
        Expr::mut_write(name.clone(), Occurrence::mint(), value).with_ty(unit_ty()),
        rest,
    )
}

/// `lookup`, a `(m, 𝑘) ▷ lookup?`, as a lookup of `key` in `d`'s base: `(base, key) ▷ lookup?`.
/// It answers as [`fall_back_lookup`] does where `puts` is empty.
fn base_lookup(lookup: &Expr, d: &DeltaVars, key: Expr) -> Expr {
    let _g = provenance::enter(
        lookup.node_id(),
        "transact.map_delta",
        provenance::Nature::Expansion,
    );
    in_map(lookup, d, &d.base, key)
}

/// `(map, key) ▷ f`, where `lookup` is `(m, 𝑘) ▷ f` and `map` is a part of `d`.
fn in_map(lookup: &Expr, d: &DeltaVars, map: &Name, key: Expr) -> Expr {
    let TypedExprNode::Apply { function, .. } = &lookup.node else {
        unreachable!("a lookup is an application")
    };
    let Type::Tuple(operand_tys) = &argument_of(lookup).ty else {
        unreachable!("a lookup applies to a tuple")
    };
    let ty = if map == &d.puts {
        &d.puts_ty
    } else {
        &d.map_ty
    };
    let arg_ty = Type::Tuple(vec![ty.clone(), operand_tys[1].clone()]);
    let arg = Expr::tuple(vec![tvar(map, ty.clone()), key]).with_ty(arg_ty.clone());
    let function = function
        .duplicate()
        .with_ty(Type::fun(arg_ty, lookup.ty.clone()));
    Expr::apply(arg, function).with_ty(lookup.ty.clone())
}

/// `lookup`, a `(m, 𝑘) ▷ lookup?`, as a lookup of `key` in `d`'s puts that falls back to one in
/// its base: ``{ (puts, key) ▷ lookup? ▷ variant_is(`some) → (puts, key) ▷ lookup?; true →
/// (base, key) ▷ lookup? }``. It binds no name: later passes copy a term with `duplicate`, which
/// keeps each binder, so a binder here would get one binding site per copy, and freshening a
/// copied term requires one. The second lookup in the puts costs the keys the block wrote.
fn fall_back_lookup(lookup: &Expr, d: &DeltaVars, key: Expr) -> Expr {
    let _g = provenance::enter(
        lookup.node_id(),
        "transact.map_delta",
        provenance::Nature::Expansion,
    );
    let hit = in_map(lookup, d, &d.puts, key.duplicate());
    let branches = vec![
        Branch {
            pattern: None,
            guard: tag_test(&hit, V_SOME),
            body: in_map(lookup, d, &d.puts, key.duplicate()),
        },
        Branch {
            pattern: None,
            guard: Expr::lit(Lit::Bool(true)).with_ty(Type::Base(BaseType::Bool)),
            body: in_map(lookup, d, &d.base, key),
        },
    ];
    Expr::new(TypedExprNode::Case {
        scrutinee: None,
        branches,
        refuted: Vec::new(),
    })
    .with_ty(lookup.ty.clone())
}
