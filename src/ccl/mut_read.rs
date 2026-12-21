//! Naming a block's mutable-variable reads, so a refinement mentions the value
//! read rather than the variable.
//!
//! [`run`] is the phase, between [`crate::ccl::anf`] and
//! [`crate::ccl::infer::infer`]; [`unbind`] gives the reads their positions back
//! once inference has run. A block — one statement spine — is cut into **read
//! segments** by its writes, and the reads in a segment denote one value. The
//! first read in a segment binds that value ahead of the statement performing
//! it, and every read after it in the segment references the binder.
//!
//! Before:
//!
//! ```text
//! let n = match m { `ping(s) → s; `close(_) → 0 } in n
//! ```
//!
//! After:
//!
//! ```text
//! let __read ^= m in let n = match __read { `ping(s) → s; `close(_) → 0 } in n
//! ```
//!
//! Every use of a binder this pass **mints** precedes the write that ended its
//! segment. That is what [`unbind`] substitutes back on, and it holds of the
//! tree this pass produces and of no later one.
//!
//! # A read A-normalization already named
//!
//! A-normalization hoists a read out of every value position it can move one
//! out of, into a binding at the read's source position, so that a hoist beside
//! it does not overtake it (`crate::ccl::anf`, "A mutable-variable read is not
//! atomic"). [`spine`] seals the one standing at a segment's first read, making
//! it that segment's binder, and drops a later read's binding as an alias of
//! the binder already open. The hoisted bindings divide nothing: a segment ends
//! at a write.
//!
//! **A sealed binding stays a binding.** Replacing it with one of this pass's
//! own would put its uses under [`unbind`], and a use A-normalization hoisted
//! out of a value position can stand after the write that ended the segment —
//! `(x, g(x))`, where `g` writes through a `Mut` parameter, hoists the call and
//! leaves the element reading `x` after it. Substituted back there, the element
//! reads the written value. The hoisted binding is what holds the read at its
//! source position, so [`unbind`] leaves it alone ([`Name::is_mut_read`]).
//!
//! **A sealed binding outlives every later pass.** Nothing removes one as such.
//! [`crate::ccl::inline`]'s read-once rule drops the ones read exactly once
//! whose definiens no write in the body disturbs, and
//! [`crate::ccl::mut_elim`] inlines the ones standing on a writer's spine; one
//! read twice, spelled in a type, or blocked by a write reaches planning as an
//! opaque `let`. A diagnostic raised past inference — lambda-elim's, or
//! op-conversion's — therefore spells such a read `__anf`, the respelling below
//! reaching inference errors alone.
//!
//! What is left to mint for is the one value position A-normalization leaves in
//! place: a value-position `match`'s **scrutinee**, whose naming would carry a
//! dependent result's binders into a type that then passes under them, which is
//! why that pass leaves it (`crate::ccl::anf`, "Five recognition contracts").
//! The scrutinee above is that position. Every other position either has a
//! binding already or is one both passes leave alone (below).
//!
//! # Why a read gets a name
//!
//! No type may depend on a mutable variable, which has no single value for one
//! to refer to (`src/ccl/design/mutability.md`, "A read is named while inference
//! runs"). Inference refines a computed value by the term that computed it, so a read
//! reaching an operand puts the mutable variable in that operand's refinement:
//! `x ^+ 1` types as `{Int | __elem == x + 1}`, which names `x` where nothing
//! binds it. Read through a binder, the same operand types as `{Int | __elem ==
//! __read ^+ 1}`.
//!
//! The binding is [opaque](crate::ccl::BindingTransparency::Opaque). A
//! transparent binder carries its definiens, so a type lifted out of its scope
//! reads `x` back in the binder's place, which is the mutable variable in a
//! refinement again.
//!
//! # A read binder in a diagnostic
//!
//! [`read_respelling`] maps each binder back to the variable it reads, and
//! `compile_program` applies the rename to an inference error's types and the
//! binders it names. The binder exists for inference, so a message carrying one
//! names something the reader cannot look up.
//!
//! # What ends a segment
//!
//! A write or an explicit borrow ends the segment of its mutable variable. A call whose
//! effects are not known yet may write captured transactional state, so it ends those
//! variables' segments. Induction variables cannot be written through captures, so their
//! segments remain open unless they are written or explicitly borrowed. An unresolved
//! borrowed parameter may be transactional and is handled conservatively.
//!
//! A call to a let-bound function that writes nothing ends no segment
//! ([`crate::ccl::mut_scope::functions_writing_nothing`]). Such a function's body holds no
//! write, borrow or `with begin():`, and calls only primitives, trait functions that cause
//! nothing, and other such functions. `std::keys` is one, so `keys(x)` inside a block reads
//! the segment's `x`.
//!
//! # Positions this pass does not rewrite
//!
//! A borrow's root and `await_final`'s operand retain their place identity. Place indices and
//! ordinary arguments read values, including a mutable collection used as a function.
//!
//! **A refined cast's value.** A cast target that refines its domain holds a
//! copy of the term being cast, and inference dedups the two by structural
//! equality. The copy rides a type slot, so rewriting the term alone leaves them
//! unequal — the reason A-normalization leaves the position alone as well
//! (`crate::ccl::anf`, "Five recognition contracts").
//!
//! **A block's terminal expression, when it is a bare reference.** A tail is
//! read for what it denotes rather than for what it is stamped with: a statement
//! chain's tail, a mutable variable introduction's, a `Let`'s and a lambda's all
//! deref, so a function returns a mutable variable's value.
//! A named read answers the check with a value whatever the tail is. Nothing is
//! lost, a bare reference carrying no refinement for a mutable variable to reach.
//!
//! **Anything inside a type.** The walk is over expression children, so a
//! refinement predicate riding a type slot is never descended into.
//!
//! # Where a segment continues
//!
//! A `for` body, a `with begin():` body and a lambda body are each their own
//! block, and their segments start fresh: a read inside one names its own binding
//! rather than an enclosing block's. A fresh read denotes the variable's value at
//! that point whatever the enclosing block did, and the binding lands per-call in
//! a lambda and per-iteration in a loop body that writes the variable. A write
//! anywhere inside such a block still ends the enclosing block's segment, because
//! the walk for mentions descends through the whole statement.
//!
//! Four constructs continue the segments open where they stand
//! (`src/ccl/design/mutability.md`, "Where a segment continues"):
//!
//! - **A loop body, for what it does not write.** A `For`'s body, or the lambda
//!   of a feed-only loop's `source ≫ λ`, starts with a segment open on each
//!   mutable variable it reads and never writes, under the enclosing block's
//!   binder ([`loop_body`]). No iteration changes such a variable, so one binding
//!   ahead of the loop denotes every iteration's read. The variables the loop may
//!   write are read off the same mentions a segment ends at, over the whole body
//!   ([`writes`]). A block nested in the body still starts fresh, so a read in a
//!   `with begin():` body stays inside the transaction that performs it.
//! - **A comprehension's element**, in the same sense. Its sources and guards are
//!   read in the enclosing segment, and the element reads what it does not write
//!   under the same binder. A key of `keys(x)` and a lookup `x[k]` in the element
//!   then project one read of `x`, so a key's type names the collection the
//!   lookup reads.
//! - **A `match` arm.** An arm runs at most once, where the `match` stands, after
//!   its scrutinee and guards, so it continues every segment they leave open. A
//!   read in the arm of a variable the scrutinee read names the scrutinee's
//!   binding, which makes the arm's fact about the scrutinee a fact about the
//!   arm's reads: in `match c[k]: case some(s): c[k]! += 1`, the `!` reads the
//!   `c` the fact names.
//! - **A statement spine in a value position**, such as the bindings lowering puts
//!   around a projected write. It is evaluated once where it stands, and its
//!   writes end the segments for the statements after it through
//!   `close_written`.

pub(crate) mod selections;

use crate::ccl::Occurrence;
use crate::ccl::place::{Place, PlaceRoot};
use std::collections::{HashMap, HashSet};

use crate::ccl::Duplicate;
use crate::ccl::{
    BindingTransparency, Expr, Name, Type, TypedBinding, TypedExprNode,
    ccl_utils::{free_names_in_value, spelled_in_a_type},
    lambda_elim::substitute,
    mut_scope::{Muts, is_mut_var, under_params, with_storage},
    provenance::{self, Nature},
    subst::Subst,
    symbolic::symbolic,
};

/// Bind every block's mutable-variable reads. See the module docs.
pub fn run(expr: Expr) -> Expr {
    // One recording covers every binding this pass mints: they are all the same
    // rewrite (naming the value a read denotes), so nothing inside needs a
    // narrower scope.
    let root_id = expr.node_id();
    let _g = provenance::enter(root_id, "mut_read.bind", Nature::Machinery);
    let muts = Muts::over(&expr);
    block(expr, &muts)
}

/// The immutable binder each mutable variable currently reads through, over the
/// block being walked. A variable absent from the map has no open segment: its
/// next read mints one.
type Open = HashMap<Name, Name>;

/// One minted binding, as `(binder, mutable variable it reads)`, in the order
/// the segment's reads minted them.
type Minted = Vec<(Name, Name)>;

/// Rewrite one block — a statement spine and the reads its statements perform.
fn block(expr: Expr, muts: &Muts) -> Expr {
    spine(expr, muts, &mut Open::new())
}

/// Walk the spine of a block, statement by statement, carrying the segment
/// binders open at this point.
fn spine(expr: Expr, muts: &Muts, open: &mut Open) -> Expr {
    crate::util::ensure_sufficient_stack(|| {
        let rebuild = rebuilder(&expr);
        match expr.node {
            TypedExprNode::Let {
                mut binding,
                bound_expr,
                body,
            } => {
                // A-normalization has already put a binding at this read's source
                // position (`crate::ccl::anf`, "A mutable-variable read is not
                // atomic"), and that binding is what holds the read there — it
                // stays. The segment's first read makes it the segment binder by
                // sealing it; a later read in the same segment names the value the
                // open binder already holds, so its binding is an alias and drops
                // out. Either way the mention is the read this binding holds, so it
                // ends no segment.
                if binding.name.is_anf_temp() && is_mut_var(&bound_expr, muts) {
                    let TypedExprNode::Var(source) = &bound_expr.node else {
                        unreachable!("is_mut_var matched a Var")
                    };
                    if let Some(open_binder) = open.get(source).cloned() {
                        let body = spine(*body, muts, open);
                        return substitute(body, &binding.name, &Expr::var(open_binder));
                    }
                    binding.transparency = BindingTransparency::Opaque;
                    open.insert(source.clone(), binding.name.clone());
                    let body = spine(*body, muts, open);
                    return rebuild(TypedExprNode::Let {
                        binding,
                        bound_expr,
                        body: Box::new(body),
                    });
                }
                // `await_final(x)` reads `x`, so its binding is sealed for the reason a read's
                // is: a transparent binder reads `x` back into a type lifted out of its scope.
                // The bound expression decides this, so a source-written binding is sealed as an
                // A-normalization temp is. It opens no segment. Its value is the one the writes
                // settle to, not the one this point of the block holds.
                if is_await_final_of_mut(&bound_expr, muts) {
                    binding.transparency = BindingTransparency::Opaque;
                    let body = spine(*body, muts, open);
                    return rebuild(TypedExprNode::Let {
                        binding,
                        bound_expr,
                        body: Box::new(body),
                    });
                }
                let mut minted = Minted::new();
                let bound_expr =
                    if binding.parameter_mode == crate::ccl::place::ParameterMode::Borrow {
                        place_operand(*bound_expr, muts, open, &mut minted)
                    } else {
                        operand(*bound_expr, muts, open, &mut minted)
                    };
                // Keep a loan's result in a lifted type, and likewise a committed
                // read through an address. Resolving the latter introduces the root
                // names. Its reference operand takes the ordinary value path above.
                if let TypedExprNode::Apply { argument, function } = &bound_expr.node
                    && (lends_place(argument)
                        || matches!(
                            function.node,
                            TypedExprNode::Builtin(
                                crate::ccl::Builtin::RefHistory(_)
                                    | crate::ccl::Builtin::RefFinal(_)
                            )
                        ))
                {
                    binding.transparency = BindingTransparency::Opaque;
                }
                close_written(&bound_expr, muts, open);
                let inner = if binding.parameter_mode == crate::ccl::place::ParameterMode::Borrow {
                    under_params(muts, std::slice::from_ref(&binding))
                } else {
                    std::borrow::Cow::Borrowed(muts)
                };
                let body = spine(*body, &inner, open);
                wrap(
                    minted,
                    rebuild(TypedExprNode::Let {
                        binding,
                        bound_expr: Box::new(bound_expr),
                        body: Box::new(body),
                    }),
                )
            }

            TypedExprNode::ExprStmt { expr: effect, body } => {
                let mut minted = Minted::new();
                let effect = operand(*effect, muts, open, &mut minted);
                close_written(&effect, muts, open);
                let body = spine(*body, muts, open);
                wrap(
                    minted,
                    rebuild(TypedExprNode::ExprStmt {
                        expr: Box::new(effect),
                        body: Box::new(body),
                    }),
                )
            }

            // An `impl` or `instance` block's functions are a statement as a `let` is, each
            // definition evaluated at it, and the body continues the same block.
            TypedExprNode::DefGroup { bindings, body } => {
                let mut minted = Minted::new();
                let bindings = bindings
                    .into_iter()
                    .map(|(binding, def)| {
                        let def = operand(def, muts, open, &mut minted);
                        close_written(&def, muts, open);
                        (binding, def)
                    })
                    .collect();
                let body = spine(*body, muts, open);
                wrap(
                    minted,
                    rebuild(TypedExprNode::DefGroup {
                        bindings,
                        body: Box::new(body),
                    }),
                )
            }

            // The introduction is a spine statement like any other, and its body
            // continues the same block — with one more mutable variable in scope.
            TypedExprNode::MutDecl {
                storage,
                binding,
                init,
                body,
            } => {
                let mut minted = Minted::new();
                let init = operand(*init, muts, open, &mut minted);
                close_written(&init, muts, open);
                let inner = with_storage(muts, &binding, storage);
                let body = spine(*body, &inner, open);
                wrap(
                    minted,
                    rebuild(TypedExprNode::MutDecl {
                        storage,
                        binding,
                        init: Box::new(init),
                        body: Box::new(body),
                    }),
                )
            }

            // The block's terminal expression: an operand whose bindings seal around
            // it, since there is no statement after it to scope them over. A bare
            // reference there is left alone — the tail is the third place position
            // (module docs, "Positions this pass does not rewrite").
            node => {
                let terminal = rebuild(node);
                if is_mut_var(&terminal, muts) {
                    return terminal;
                }
                let mut minted = Minted::new();
                let out = operand(terminal, muts, open, &mut minted);
                wrap(minted, out)
            }
        }
    })
}

/// A loan in a call's argument, including a parameter list.
fn lends_place(argument: &Expr) -> bool {
    match &argument.node {
        TypedExprNode::Borrow(_) => true,
        TypedExprNode::Arguments(items) | TypedExprNode::Tuple(items) => {
            items.iter().any(lends_place)
        }
        TypedExprNode::Let { body, .. } => lends_place(body),
        _ => false,
    }
}

/// Whether `e` is `x ▷ await_final` for a mutable variable `x` in `muts`.
fn is_await_final_of_mut(e: &Expr, muts: &Muts) -> bool {
    matches!(&e.node, TypedExprNode::Apply { function, argument }
        if matches!(&function.node, TypedExprNode::Builtin(b) if b.observes_cell())
            && is_mut_var(argument, muts))
}

/// A place position retains a bare mutable reference; other expressions remain operands.
fn place_operand(expr: Expr, muts: &Muts, open: &mut Open, minted: &mut Minted) -> Expr {
    if is_mut_var(&expr, muts) {
        expr
    } else {
        operand(expr, muts, open, minted)
    }
}

/// Rewrite an expression evaluated at one point of the enclosing block: replace
/// each read of a mutable variable with its segment binder, minting one (into
/// `minted`, for the caller to seal ahead of the statement) at the segment's
/// first read.
fn operand(mut expr: Expr, muts: &Muts, open: &mut Open, minted: &mut Minted) -> Expr {
    crate::util::ensure_sufficient_stack(|| {
        match &mut expr.node {
            // The read. The node keeps its identity: it is the same reference,
            // resolved to a name that denotes the value rather than the variable.
            TypedExprNode::Var(name) if muts.contains(name) => {
                *name = read_binder(name, open, minted);
                expr
            }

            // A place position on both sides — see the module docs. Neither child
            // is descended into when it is a bare reference; anything else in those
            // positions is an ordinary operand. A borrow retains its operand explicitly.
            TypedExprNode::Apply { function, argument } => {
                **function = place_operand(std::mem::take(function), muts, open, minted);
                if !matches!(
                    &function.node,
                    TypedExprNode::Builtin(op) if op.takes_cell_name()
                ) {
                    **argument = operand(std::mem::take(argument), muts, open, minted);
                }
                expr
            }

            // Each of these bodies is its own block (module docs, "Where a segment continues").
            // What sits beside the body — a loop's source, a match's scrutinee and
            // guards — is evaluated in the enclosing block and stays an operand of
            // the statement carrying it.
            TypedExprNode::Lambda { params, body } => {
                let inner = under_params(muts, params);
                **body = block(std::mem::take(body), &inner);
                expr
            }

            TypedExprNode::For { iter, body, .. } => {
                **iter = operand(std::mem::take(iter), muts, open, minted);
                **body = loop_body(std::mem::take(body), muts, open, minted);
                expr
            }

            // A loop that writes no mutable variable declared before it, lowered as
            // `source ≫ (λ target → body)` (`Expr::for_loop`). Lowering builds no
            // other `Compose` in a term, so the lambda is a loop body rather than a
            // function value.
            TypedExprNode::Compose(stages) => {
                let [source, stage] = stages.as_mut_slice() else {
                    panic!(
                        "a `Compose` before inference is a for loop's `source ≫ λ`, got {} stages",
                        stages.len()
                    )
                };
                let TypedExprNode::Lambda { body, .. } = &mut stage.node else {
                    panic!(
                        "a `Compose` before inference is a for loop's `source ≫ λ`, got stage {}",
                        symbolic(stage)
                    )
                };
                *source = operand(std::mem::take(source), muts, open, minted);
                **body = loop_body(std::mem::take(body), muts, open, minted);
                expr
            }

            TypedExprNode::Begin { body, .. } => {
                **body = block(std::mem::take(body), muts);
                expr
            }

            // A comprehension is still in surface form here
            // (`crate::ccl::comprehension` builds its `cast` after this pass), so
            // each part is treated as the position it becomes.
            //
            // **The element is a loop body**: it becomes the per-element lambda's
            // body, evaluated once per position where the comprehension stands. A
            // variable no position writes holds one value across them, so the element
            // reads it through the enclosing segment's binder ([`loop_body`]), as a
            // `for` body does. A key of `keys(x)` and a lookup `x[k]` in the element
            // then project one read of `x`, so the key is a key of the collection it is
            // looked up in.
            //
            // **A generator source and a guard arrive named.** Both reach the cast's
            // refinement predicate, and A-normalization renames their reads to a
            // binding ahead of the comprehension (`crate::ccl::anf`, `name_reads`),
            // which this pass seals like any other.
            TypedExprNode::Comprehension { element, .. } => {
                **element = loop_body(std::mem::take(element), muts, open, minted);
                expr
            }

            TypedExprNode::Case {
                scrutinee,
                branches,
                ..
            } => {
                if let Some(scrutinee) = scrutinee {
                    **scrutinee = operand(std::mem::take(scrutinee), muts, open, minted);
                }
                for branch in branches.iter_mut() {
                    branch.guard = operand(std::mem::take(&mut branch.guard), muts, open, minted);
                }
                // An arm runs after the scrutinee and the guards, at most once, where the
                // `match` stands, so it continues every segment they leave open (module docs,
                // "Where a segment continues").
                let mut inherited = open.clone();
                if let Some(scrutinee) = scrutinee {
                    close_written(scrutinee, muts, &mut inherited);
                }
                for branch in branches.iter() {
                    close_written(&branch.guard, muts, &mut inherited);
                }
                for branch in branches.iter_mut() {
                    branch.body = spine(
                        std::mem::take(&mut branch.body),
                        muts,
                        &mut inherited.clone(),
                    );
                }
                expr
            }

            // **A refined cast's value.** The predicate on the target is a *copy* of
            // the term below it, and inference dedups the two by structural
            // equality (`crate::ccl::anf`, "Five recognition contracts"). This
            // pass cannot rewrite the copy — it never descends into a type — so it
            // rewrites neither, and the mention ends the segment as any other does.
            TypedExprNode::Cast { target, .. } if target.carries_refinement() => expr,

            // A statement spine met in a value position (a plan bound to a name, a
            // branch that computes before it answers, the bindings lowering puts around a
            // projected write) is evaluated once, where it stands, so it continues the
            // segments open there (module docs, "Where a segment continues"). Its writes end them for the statements after it in the enclosing
            // block through `close_written`, which walks the whole statement.
            TypedExprNode::Let { .. }
            | TypedExprNode::DefGroup { .. }
            | TypedExprNode::ExprStmt { .. }
            | TypedExprNode::MutDecl { .. } => spine(expr, muts, &mut open.clone()),

            _ => {
                expr.map_children(|child| operand(child, muts, open, minted));
                expr
            }
        }
    })
}

/// The binder standing for `name`'s value over the open segment, minting one at
/// the segment's first read.
fn read_binder(name: &Name, open: &mut Open, minted: &mut Minted) -> Name {
    if let Some(binder) = open.get(name) {
        return binder.clone();
    }
    let binder = Name::mut_read();
    open.insert(name.clone(), binder.clone());
    minted.push((binder.clone(), name.clone()));
    binder
}

/// Rewrite a loop body as a block of its own whose reads of a variable the
/// loop never writes go through the enclosing segment's binder (module docs,
/// "Where a segment continues").
///
/// The body's block starts with those binders open. One the enclosing segment
/// has not opened yet is minted provisionally and handed to `minted` only if the
/// rewritten body uses it: a mention a nested block makes reads through a
/// binding of that block's own, and a mention that survives the rewrite closes
/// the body's segment as it would any other.
fn loop_body(body: Expr, muts: &Muts, open: &mut Open, minted: &mut Minted) -> Expr {
    let mut written = HashSet::new();
    writes(&body, muts, &mut written);
    let mut invariant: Vec<Name> = free_names_in_value(&body)
        .into_iter()
        .filter(|name| muts.contains(name) && !written.contains(name))
        .collect();
    // Sorted, so the bindings land in an order the program decides.
    invariant.sort();
    let mut inner = Open::new();
    let mut provisional = Minted::new();
    for name in invariant {
        let binder = open.get(&name).cloned().unwrap_or_else(|| {
            let binder = Name::mut_read();
            provisional.push((binder.clone(), name.clone()));
            binder
        });
        inner.insert(name, binder);
    }
    let body = spine(body, muts, &mut inner);
    let used = free_names_in_value(&body);
    for (binder, name) in provisional {
        if used.contains(&binder) {
            open.insert(name.clone(), binder.clone());
            minted.push((binder, name));
        }
    }
    body
}

/// Collect the mutable variables `expr` may write: a [`TypedExprNode::MutWrite`]'s
/// target, and a place a call borrows (module docs, "What ends a segment"). The walk reaches
/// every child, nested blocks included.
fn writes(expr: &Expr, muts: &Muts, out: &mut HashSet<Name>) {
    if muts.call_may_write_captured(expr) {
        out.extend(muts.captured_writers().cloned());
    }
    match &expr.node {
        TypedExprNode::MutWrite {
            place:
                Place {
                    root: PlaceRoot::Binding(name),
                    ..
                },
            ..
        } => {
            out.insert(name.clone());
        }
        TypedExprNode::Borrow(place) if place.binding().is_some_and(|name| muts.contains(name)) => {
            out.insert(place.binding_name().clone());
        }
        _ => {}
    }
    expr.walk_children(|child| writes(child, muts, out));
}

/// End the segment of every mutable variable `stmt` still mentions: each such
/// mention is a position the variable may be written through (module docs,
/// "What ends a segment"). Reads have already been rewritten, so a mention that
/// survives is not one.
///
/// The walk reaches every child, sub-blocks included: a write nested in one ends
/// the enclosing block's segment too. A binder minted for *this* statement is
/// sealed by [`wrap`] after this walk, so the `Var` its binding reads is not in
/// the tree yet and closes nothing. One minted inside a sub-block is: the
/// sub-block is already rewritten when the walk reaches it, and the `Var` its
/// binding reads is a mention like any other. So a read after a sub-block that
/// reads the same variable opens a fresh segment — `a = x ^+ 0; ys = [… x …]; b
/// = x ^+ 0` gets two binders, and `a == b` is not provable. Conservative, not
/// wrong: the sub-block's own statements may write.
fn close_written(stmt: &Expr, muts: &Muts, open: &mut Open) {
    if muts.call_may_write_captured(stmt) {
        open.retain(|name, _| !muts.can_be_written_by_capture(name));
    }
    match &stmt.node {
        TypedExprNode::Var(name)
        | TypedExprNode::Borrow(Place {
            root: PlaceRoot::Binding(name),
            ..
        })
        | TypedExprNode::MutWrite {
            place:
                Place {
                    root: PlaceRoot::Binding(name),
                    ..
                },
            ..
        } => {
            open.remove(name);
        }
        _ => {}
    }
    stmt.walk_children(|child| close_written(child, muts, open));
}

/// Seal `minted`'s bindings around `body`, outermost first, so a later read's
/// binder is in scope under an earlier one's.
fn wrap(minted: Minted, body: Expr) -> Expr {
    minted
        .into_iter()
        .rev()
        .fold(body, |body, (binder, source)| {
            let mut binding = TypedBinding::new_unannotated(binder, Occurrence::mint());
            binding.transparency = BindingTransparency::Opaque;
            Expr::let_in(binding, Expr::var(source), body)
        })
}

/// Rebuild a node at `e`'s identity, carrying the slots lowering pre-stamps
/// (a `for`-loop's `Compose` kind stamp, a user annotation) forward — the same
/// rebuild [`crate::ccl::anf`] uses, and for the same reason.
fn rebuilder(e: &Expr) -> impl Fn(TypedExprNode) -> Expr + use<> {
    let id = e.node_id();
    let ty = e.ty.clone();
    let annotation = e.user_annotation.clone();
    move |node| {
        let mut out = Expr::preserve(id, node).with_ty(ty.clone());
        out.user_annotation = annotation.clone();
        out
    }
}

// ---------------------------------------------------------------------------
// Respelling: a read binder in a diagnostic
// ---------------------------------------------------------------------------

/// The rename spelling each read-segment binder in `expr` as the mutable
/// variable it reads: `[__read ↦ x]` for the binder opened on a read of `x`.
///
/// For a message and nothing else. `compile_program` applies it to an inference
/// error's types on the way out, past the point anything types them again.
/// Substituting the variable into a type inference still holds would put the
/// variable in that type, and a mutable variable has no single value for a type to
/// refer to.
///
/// A binder the user wrote keeps its spelling. `x0 ^= x` names the read `x0`,
/// and respelling it `x` reports a name the program does not use at that point,
/// so the rename covers the binders [`run`] and [`crate::ccl::anf`] mint — those
/// with no source spelling.
pub fn read_respelling(expr: &Expr, ids: crate::ccl::Ids) -> Subst {
    let mut out = Subst::id().copying(ids);
    respell(expr, &Muts::new(), &mut out);
    out
}

/// Walk for read-segment bindings, carrying the mutable variables in scope.
fn respell(expr: &Expr, muts: &Muts, out: &mut Subst) {
    crate::util::ensure_sufficient_stack(|| {
        match &expr.node {
            // The two binders that put a mutable variable in scope, each over its
            // own sub-tree: a declaration over its body, a borrowed
            // parameter over the lambda's.
            TypedExprNode::MutDecl {
                storage,
                binding,
                init,
                body,
            } => {
                respell(init, muts, out);
                respell(body, &with_storage(muts, binding, *storage), out);
                return;
            }
            TypedExprNode::Lambda { params, body } => {
                respell(body, &under_params(muts, params), out);
                return;
            }
            // A read-segment binding: opaque, bound to a bare read, and named by a
            // binder a pass minted.
            TypedExprNode::Let {
                binding,
                bound_expr,
                ..
            } if binding.transparency == BindingTransparency::Opaque
                && binding.name.source_spelling().is_none() =>
            {
                if let TypedExprNode::Var(source) = &bound_expr.node
                    && muts.contains(source)
                {
                    *out = out.extended_rename(binding.name.clone(), source.clone());
                }
            }
            _ => {}
        }
        expr.walk_children(|child| respell(child, muts, out));
    })
}

// ---------------------------------------------------------------------------
// Unbinding: giving the reads back their positions
// ---------------------------------------------------------------------------

/// Substitute every read-segment binder this pass minted back into the reads
/// that named it, putting those reads back at the positions lowering gave them.
///
/// Runs immediately after inference, before [`crate::ccl::inline`]. The binding
/// exists to hold a name a refinement can mention while inference runs; past
/// that, a bare read is what every downstream recognizer reads — a write's value,
/// a feed, a loop body's accumulator reference — and an extra binding on a
/// writer's spine is an extra operator in the graph.
///
/// **A binder some type spells stays.** A type lifted past an opaque binder keeps
/// the binder rather than its definiens
/// ([`BindingTransparency`](crate::ccl::BindingTransparency)), so dropping the
/// binding would leave those types naming a binder the tree no longer holds.
/// That is the case this pass was minted for, and the one where the binding
/// earns its place downstream.
///
/// **Here, and not in [`crate::ccl::inline`]'s alias collapse.** A use may be
/// substituted back past the write that ended its segment only because every use
/// precedes that write, which holds of the tree this pass produced and of no
/// later one: `inline` moves uses — collapsing `y = __read` puts a use wherever
/// `y` stood, including past the write — so the same rewrite there is unsound.
///
/// **Only the binders this pass minted.** A binding A-normalization hoisted and
/// [`run`] sealed holds its read at that read's source position, and its uses
/// carry no such ordering (module docs, "A read A-normalization already
/// named"); [`Name::is_mut_read`] is what separates the two.
pub fn unbind(expr: Expr) -> Expr {
    let root_id = expr.node_id();
    let _g = provenance::enter(root_id, "mut_read.unbind", Nature::Machinery);
    unbind_go(expr)
}

fn unbind_go(mut expr: Expr) -> Expr {
    expr.map_children(unbind_go);
    let TypedExprNode::Let { binding, .. } = &expr.node else {
        return expr;
    };
    if !binding.name.is_mut_read() || spelled_in_a_type(&expr, &binding.name) {
        return expr;
    }
    let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = expr.node
    else {
        unreachable!("matched immediately above")
    };
    debug_assert!(
        matches!(bound_expr.node, TypedExprNode::Var(_)),
        "a read-segment binding is bound to a bare reference, got {}",
        symbolic(&bound_expr),
    );
    substitute(*body, &binding.name, &bound_expr)
}

// ---------------------------------------------------------------------------
// Revealing: naming the value a read took, once mutability elimination has
// ---------------------------------------------------------------------------

/// The `let`s of a tree by binder name, each with its node, its definiens, and its interval in
/// [`reveal_go`]'s visiting order: its own index and the last index under it.
type Definiens = HashMap<Name, Vec<Definition>>;

struct Definition {
    at: provenance::NodeId,
    value: Expr,
    interval: (usize, usize),
}

/// Make every opaque `let` transparent, in the tree and in the terms its types hold, and restate
/// each type that names one of its binders outside the binder's scope by the binder's definiens.
///
/// Runs at the end of mutability elimination ([`crate::ccl::mut_elim::run`]). A read binder is
/// opaque while inference runs because its definiens is a mutable variable, which no type may
/// name. Mutability elimination gives each value the variable holds a binder of its own, so a
/// read binder's definiens is then a value like any other, and a type lifted past the binder
/// reads it by that definiens as it does past a transparent `let`
/// (`src/ccl/design/ir.md`, "Every stored type is well-scoped"). A type lifted past several
/// binders is restated through each, outermost last: a read's definiens is a version binder,
/// whose own definiens the type reads past that one.
///
/// A value a loop computed has no definiens a type outside the loop can state: it reads the
/// loop's history, a `letrec` binder. Such a value, and the loop's history itself, are hidden
/// where a type leaves their scope instead ([`hide_at_loop_exits`]).
///
/// A binder's name is not unique in the tree: a definition's specializations are clones of one
/// body, each binding the same names to definientia of its own. A type naming a binder out of its
/// scope is restated by the `let` inside the nearest node around the type, the type's own node
/// included, that holds a `let` binding the name: where that node holds one, it is the `let`
/// the type was lifted past. Where it holds several, the name is left as it is.
pub(crate) fn reveal(root: &mut Expr) {
    let mut loops = HashSet::new();
    letrec_binders(root, &mut loops);
    // A term a type holds is a copy of the tree's, and the two are compared by normal form, which
    // discharges a transparent `let` and keeps an opaque one. A `let` is made transparent in
    // both, or the copies stop denoting one term.
    let memo = crate::ccl::ccl_utils::PredMemo::new();
    crate::ccl::ccl_utils::walk_nodes_mut(root, &memo, &|_| true, &mut |e| match &mut e.node {
        TypedExprNode::Let { binding, .. }
            if binding.transparency == BindingTransparency::Opaque =>
        {
            binding.transparency = BindingTransparency::Transparent;
            true
        }
        _ => false,
    });
    fn collect(e: &mut Expr, loops: &mut HashSet<Name>) {
        if let TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } = &mut e.node
            && loops
                .iter()
                .any(|h| crate::ccl::ccl_utils::is_free(h, bound_expr))
        {
            loops.insert(binding.name.clone());
        }
        e.walk_children_mut(|c| collect(c, loops));
    }
    collect(root, &mut loops);
    let mut definiens = Definiens::new();
    let mut last = Vec::new();
    number(root, &loops, &mut definiens, &mut last);

    reveal_go(
        root,
        &mut Vec::new(),
        &mut Vec::new(),
        &mut 0,
        &last,
        &definiens,
    );
    if !loops.is_empty() {
        hide_at_loop_exits(root, &mut Vec::new(), &loops, &mut HashMap::new());
    }
}

/// A channel's nominal domain can stand for a position projected from a value built by
/// a recurrence. Channel assembly reveals that dependence after the first exit check.
pub(crate) fn close_resolved_domains(root: &mut Expr, domains: &HashMap<Name, Type>) {
    let reads: HashSet<_> = domains
        .values()
        .flat_map(crate::ccl::subst::type_free_vars)
        .collect();
    if reads.is_empty() {
        return;
    }
    let mut loops = HashSet::new();
    letrec_binders(root, &mut loops);
    if !loops.is_disjoint(&reads) {
        hide_at_loop_exits(root, &mut Vec::new(), &loops, &mut HashMap::new());
    }
}

/// Number `e`'s nodes in [`reveal_go`]'s visiting order, recording at each node's index the
/// last index under it, and record each `let` a loop did not compute in `definiens`.
fn number(e: &mut Expr, loops: &HashSet<Name>, definiens: &mut Definiens, last: &mut Vec<usize>) {
    let index = last.len();
    last.push(index);
    let own = match &e.node {
        TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } if !loops.contains(&binding.name) => Some((
            binding.name.clone(),
            e.node_id(),
            bound_expr.as_ref().clone_preserving_ids(),
        )),
        _ => None,
    };
    crate::ccl::scope::for_each_scoped_item_mut(e, &mut |item| {
        if let crate::ccl::scope::ScopedItemMut::Child(c) = item {
            number(c, loops, definiens, last);
        }
    });
    last[index] = last.len() - 1;
    if let Some((name, at, value)) = own {
        definiens.entry(name).or_default().push(Definition {
            at,
            value,
            interval: (index, last[index]),
        });
    }
}

/// Every `letrec` binder in `e`.
fn letrec_binders(e: &Expr, out: &mut HashSet<Name>) {
    if let TypedExprNode::LetRec { bindings, .. } = &e.node {
        out.extend(bindings.iter().map(|(b, _)| b.name.clone()));
    }
    e.walk_children(|c| letrec_binders(c, out));
}

/// Hide, in each type outside the scope of a loop's history or of a value a loop computed
/// (`loops`), what it states about them, and box each value carrying such a type across the
/// scope's exit at the hidden type.
///
/// No term outside the scope spells a loop's history or what the loop computed from it. A type
/// there that states it holds an existential instead ([`hidden`]): a collection over a domain
/// the value refines is a collection over some subset of the domain's base, which only a term
/// builds (`src/ccl/design/type-inference.md`, "Only a term builds a sum"). Two values carry
/// such a type out: a `letrec`'s or `let`'s own result, and a value fed to a channel declared
/// outside the scope. `channels` holds the channels whose place type changed, by name, with
/// that place type: every reference to the channel's place in its scope is stated at it.
fn hide_at_loop_exits(
    e: &mut Expr,
    scope: &mut Vec<Name>,
    loops: &HashSet<Name>,
    channels: &mut HashMap<Name, Type>,
) {
    let mut changed = false;
    e.walk_type_slots_mut(|ty| {
        if !channels.is_empty() {
            *ty = places_restated(ty, channels);
        }
        let out_of_scope = |n: &Name| loops.contains(n) && !scope.contains(n);
        if crate::ccl::subst::type_free_vars(ty)
            .iter()
            .any(out_of_scope)
        {
            *ty = hidden(ty, &out_of_scope);
            changed = true;
        }
    });
    let id = e.node_id();
    if changed
        && let TypedExprNode::Let { binding, .. } = &e.node
        && binding.ty.as_feed().is_some()
    {
        channels.insert(binding.name.clone(), binding.ty.clone());
    }
    let depth = scope.len();
    crate::ccl::scope::for_each_scoped_item_mut(e, &mut |item| match item {
        crate::ccl::scope::ScopedItemMut::Scope(names) => {
            scope.truncate(depth);
            scope.extend(names.iter().cloned());
        }
        crate::ccl::scope::ScopedItemMut::Child(c) => hide_at_loop_exits(c, scope, loops, channels),
        _ => {}
    });
    scope.truncate(depth);
    let _g = provenance::enter(id, "mut_read.hide_at_loop_exit", Nature::Machinery);
    let ty = e.ty.clone();
    match &mut e.node {
        // The result crosses the exit carrying what the exit hides only where its type reads
        // one of the binders the node itself binds.
        TypedExprNode::LetRec { bindings, body } => {
            let own: Vec<Name> = bindings.iter().map(|(b, _)| b.name.clone()).collect();
            if reads_any(&body.ty, &own) {
                box_at(body, ty);
            }
        }
        TypedExprNode::Let { binding, body, .. } if loops.contains(&binding.name) => {
            if reads_any(&body.ty, std::slice::from_ref(&binding.name)) {
                box_at(body, ty);
            }
        }
        TypedExprNode::Feed { name, value, .. } => {
            if let Some((_, row)) = channels.get(name).and_then(Type::as_feed)
                && value.ty != *row
            {
                box_at(value, row.clone());
            }
        }
        _ => {}
    }
}

/// Whether `ty` reads any of `names`.
fn reads_any(ty: &Type, names: &[Name]) -> bool {
    let free = crate::ccl::subst::type_free_vars(ty);
    names.iter().any(|n| free.contains(n))
}

/// Restate a channel's references and collection reads at its assembled row type.
fn places_restated(ty: &Type, channels: &HashMap<Name, Type>) -> Type {
    if let Type::Fun {
        domain,
        fun_kind: crate::ccl::FunKind::Data(_),
        ..
    } = ty.read_value_type().peel_refinements()
        && let Type::ChanDom(name, _) = domain.peel_refinements()
        && let Some(place_ty) = channels.get(name)
    {
        return if ty.is_place() {
            place_ty.clone()
        } else {
            place_ty.read_value_type().clone()
        };
    }
    let mut out = ty.clone();
    out.walk_children_mut(|c| *c = places_restated(c, channels));
    out
}

/// `value` introduced at `target`, the type a value it computes is seen at past the loop that
/// computes it ([`hide_at_loop_exits`]): at a sum by a `box`, and at a tuple, record or list
/// holding one by boxing each component where it sits. A tuple or record that is not a literal is
/// spelled out by its projections first (`mut_elim::spell_out_product`).
///
/// A `target` holding no sum is `value`'s type with facts dropped, which `value` already
/// inhabits, so `value` is left as it is.
///
/// # Panics
///
/// Where `target` is a list holding a sum and `value` is not a list literal: its elements cross
/// the exit only inside the whole list here.
fn box_at(value: &mut Expr, target: Type) {
    if !holds_sum(&target) {
        return;
    }
    if target.peel_refinements().sum().is_some() {
        crate::ccl::mut_elim::view_at(value, target);
        return;
    }
    if matches!(target.peel_refinements(), Type::Tuple(_) | Type::Record(_))
        && !matches!(
            value.node,
            TypedExprNode::Tuple(_) | TypedExprNode::Record(_)
        )
    {
        crate::ccl::mut_elim::spell_out_product(value, &target);
        let TypedExprNode::Let { body, .. } = &mut value.node else {
            unreachable!("spell_out_product binds the value")
        };
        box_at(body, target.clone());
        value.ty = target;
        return;
    }
    let component = |e: &mut Expr, t: &Type| {
        if e.ty != *t {
            box_at(e, t.clone());
        }
    };
    match (&mut value.node, target.peel_refinements()) {
        (TypedExprNode::Tuple(elems), Type::Tuple(ts)) if elems.len() == ts.len() => {
            elems.iter_mut().zip(ts).for_each(|(e, t)| component(e, t));
        }
        (TypedExprNode::Record(fields), Type::Record(ts))
            if fields
                .iter()
                .all(|entry| ts.iter().any(|(k, _)| *k == entry.label)) =>
        {
            for entry in fields.iter_mut() {
                let (_, t) = ts
                    .iter()
                    .find(|(k, _)| *k == entry.label)
                    .expect("matched above");
                component(&mut entry.value, t);
            }
        }
        (TypedExprNode::List(elems), Type::Fun { codomain, .. }) => {
            elems.iter_mut().for_each(|e| component(e, codomain));
        }
        _ => panic!(
            "a value crossing a loop's exit holds a collection over a domain the loop determines \
             inside a list that is not a literal, which is not supported: {} at {target}",
            value.ty
        ),
    }
    value.ty = target;
}

/// Whether `ty` is or contains a sum.
fn holds_sum(ty: &Type) -> bool {
    ty.peel_refinements().sum().is_some() || {
        let mut found = false;
        ty.walk_children(|c| found |= holds_sum(c));
        found
    }
}

/// `ty` as a value of it is seen outside the scope of the binders `out_of_scope` reports: a
/// collection whose domain a refinement reading one narrows is a collection over some subset
/// of the domain's base, `Σ (𝐷 : LosslessSubtypesOf(base)). 𝐷 ⤇ 𝑉`, and a fact about a value reading one
/// is dropped.
fn hidden(ty: &Type, out_of_scope: &dyn Fn(&Name) -> bool) -> Type {
    let reads = |r: &crate::ccl::Refinement| {
        crate::ccl::subst::refinement_free_vars(r)
            .iter()
            .any(out_of_scope)
    };
    let kept = |rs: &crate::ccl::RefinementSet| -> crate::ccl::RefinementSet {
        rs.iter().filter(|r| !reads(r)).cloned().collect()
    };
    // A comprehension with several generators has a product of projected
    // domains. Hide each escaping projection at the collection that binds it.
    fn bind_projections(
        ty: &mut Type,
        outside: &dyn Fn(&Name) -> bool,
        bound: &mut Vec<(Type, crate::ccl::ty::Witness)>,
    ) {
        if let Type::WitnessProjection(p) = &*ty
            && crate::ccl::subst::type_free_vars(ty).iter().any(outside)
        {
            let id = if let Some((_, w)) = bound.iter().find(|(t, _)| t == ty) {
                *w.id()
            } else {
                let w = crate::ccl::ty::Witness::mint(
                    p.witness()
                        .expect("a projection names a witness")
                        .type_kind(),
                );
                let id = *w.id();
                bound.push((ty.clone(), w));
                id
            };
            *ty = Type::WitnessRef(id);
        } else {
            ty.walk_children_mut(|child| bind_projections(child, outside, bound));
        }
    }
    // A varying fibre cannot escape as one fixed set of second coordinates. Hide
    // the entire relation as a subset of its product bound. No new key is admitted:
    // the boxed witness remains the original dependent domain.
    fn product_bound(ty: &Type, outside: &dyn Fn(&Name) -> bool) -> Option<Type> {
        match ty {
            Type::WitnessProjection(p)
                if crate::ccl::subst::type_free_vars(ty).iter().any(outside) =>
            {
                let crate::ccl::ty::TypeKind::LosslessSubtypesOf(base) = p.witness()?.type_kind()
                else {
                    return None;
                };
                Some(*base)
            }
            Type::DepTuple(parts) => {
                let parts = parts
                    .iter()
                    .map(|(name, t)| Some((name.clone(), product_bound(t, outside)?)))
                    .collect::<Option<Vec<_>>>()?;
                Some(Type::closed_dep_tuple(
                    &mut crate::ccl::infer::solver::Closed::default(),
                    parts,
                    crate::ccl::Ids::Kept,
                ))
            }
            Type::Tuple(parts) => Some(Type::tuple(
                parts
                    .iter()
                    .map(|t| product_bound(t, outside))
                    .collect::<Option<Vec<_>>>()?,
            )),
            _ => Some(ty.clone()),
        }
    }
    if let Type::Fun {
        fun_kind,
        binder,
        domain,
        codomain,
        ..
    } = ty
        && fun_kind.resolved().is_data()
        && matches!(**domain, Type::DepTuple(_))
        && crate::ccl::subst::type_free_vars(domain)
            .iter()
            .any(out_of_scope)
        && let Some(base) = product_bound(domain, out_of_scope)
        && !crate::ccl::subst::type_free_vars(&base)
            .iter()
            .any(out_of_scope)
    {
        return Type::sum_over(
            crate::ccl::ty::TypeKind::LosslessSubtypesOf(Box::new(base)),
            binder.clone(),
            hidden(codomain, out_of_scope),
        );
    }
    match ty {
        Type::Fun {
            binder,
            fun_kind,
            domain,
            codomain,
            ..
        } if fun_kind.resolved().is_data()
            && matches!(&**domain, Type::Refinement(_, rs) if rs.iter().any(reads)) =>
        {
            let Type::Refinement(base, rs) = &**domain else {
                unreachable!("matched a refined domain above")
            };
            let base = Type::refined(hidden(base, out_of_scope), kept(rs));
            Type::sum_over(
                crate::ccl::ty::TypeKind::LosslessSubtypesOf(Box::new(base)),
                binder.clone(),
                hidden(codomain, out_of_scope),
            )
        }
        Type::Refinement(base, rs) => Type::refined(hidden(base, out_of_scope), kept(rs)),
        Type::Fun { fun_kind, .. } if fun_kind.resolved().is_data() => {
            let mut out = ty.clone();
            out.walk_children_mut(|c| *c = hidden(c, out_of_scope));
            let mut bound = Vec::new();
            if let Type::Fun { domain, .. } = &mut out {
                bind_projections(domain, out_of_scope, &mut bound);
            }
            for (_, witness) in bound.into_iter().rev() {
                out = Type::sum_binding(witness, out);
            }
            out
        }
        _ => {
            let mut out = ty.clone();
            out.walk_children_mut(|c| *c = hidden(c, out_of_scope));
            out
        }
    }
}

/// [`reveal`] under `e`. `around` holds the intervals of the nodes around `e`, outermost first;
/// `index` counts the nodes visited, in the order [`number`] numbered them.
fn reveal_go(
    e: &mut Expr,
    scope: &mut Vec<Name>,
    around: &mut Vec<(usize, usize)>,
    index: &mut usize,
    last: &[usize],
    definiens: &Definiens,
) {
    let here = (*index, last[*index]);
    *index += 1;
    around.push(here);
    // The `let` a type lifted past: inside the nearest node around it holding one for `n`.
    let lifted_past = |n: &Name| -> Option<&Definition> {
        let candidates = definiens.get(n)?;
        around.iter().rev().find_map(|&(from, to)| {
            let mut inside = candidates
                .iter()
                .filter(|d| from <= d.interval.0 && d.interval.0 <= to);
            let first = inside.next()?;
            Some(inside.next().is_none().then_some(first))
        })?
    };
    e.walk_type_slots_mut(|ty| {
        // Each restatement replaces a name by a term written further in, which reads only
        // names bound around it, so the chain ends at a type naming nothing out of scope.
        loop {
            let escaped: Vec<(Name, &Definition)> = crate::ccl::subst::type_free_vars(ty)
                .into_iter()
                .filter(|n| !scope.contains(n))
                .filter_map(|n| lifted_past(&n).map(|d| (n, d)))
                .collect();
            if escaped.is_empty() {
                break;
            }
            for (n, d) in escaped {
                // The terms the restated type holds are minted for the `let` whose definiens
                // they copy.
                let _g = provenance::enter(d.at, "mut_read.reveal", Nature::Machinery);
                *ty = Subst::discharge(n, d.value.clone_preserving_ids()).apply_type(ty);
            }
        }
    });
    let depth = scope.len();
    crate::ccl::scope::for_each_scoped_item_mut(e, &mut |item| match item {
        crate::ccl::scope::ScopedItemMut::Scope(names) => {
            scope.truncate(depth);
            scope.extend(names.iter().cloned());
        }
        crate::ccl::scope::ScopedItemMut::Child(c) => {
            reveal_go(c, scope, around, index, last, definiens)
        }
        _ => {}
    });
    scope.truncate(depth);
    around.pop();
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::{ArithmeticKind, BaseType, BinOpKind, Lit, Type};

    const ADD: BinOpKind = BinOpKind::Arithmetic(ArithmeticKind::Add);

    /// `x := 0` over `body`, with `x` an induction accumulator over `Int`.
    fn accumulator(name: &Name, body: Expr) -> Expr {
        Expr::mut_decl(
            name.clone(),
            Occurrence::mint(),
            Type::mutable(Type::Hole, Type::Base(BaseType::Int)),
            Expr::lit(Lit::int(0)),
            body,
        )
    }

    fn lit(n: i64) -> Expr {
        Expr::lit(Lit::int(n))
    }

    /// `x := x + 1; x := x + 2; unit` — a write between two reads.
    fn two_segments(x: &Name) -> Expr {
        Expr::expr_stmt(
            Expr::mut_write(
                x.clone(),
                Occurrence::mint(),
                Expr::binop(Expr::var(x.clone()), ADD, lit(1)),
            ),
            Expr::expr_stmt(
                Expr::mut_write(
                    x.clone(),
                    Occurrence::mint(),
                    Expr::binop(Expr::var(x.clone()), ADD, lit(2)),
                ),
                Expr::lit(Lit::Unit),
            ),
        )
    }

    #[test]
    fn a_deep_statement_spine_fits_the_stack() {
        let mut expression = Expr::lit(Lit::Unit);
        for _ in 0..20_000 {
            expression = Expr::expr_stmt(lit(1), expression);
        }
        let mut rewritten = run(expression);
        let mut statements = 0;
        while let TypedExprNode::ExprStmt { body, .. } = rewritten.node {
            statements += 1;
            rewritten = *body;
        }
        assert_eq!(statements, 20_000);
    }

    /// Each segment gets its own binder, and the second one sits after the write
    /// that ended the first.
    #[test]
    fn a_write_starts_a_new_segment() {
        let x = Name::fresh("x");
        let out = run(accumulator(&x, two_segments(&x)));
        let s = symbolic(&out);
        assert_eq!(
            s.matches("__read ^= x").count(),
            2,
            "one binding per segment: {s}"
        );
        assert!(
            !s.contains("x + 1") && !s.contains("x + 2"),
            "no read survives in an operand: {s}"
        );
    }

    /// One segment's reads share one binder.
    #[test]
    fn reads_in_one_segment_share_a_binder() {
        let x = Name::fresh("x");
        let body = Expr::expr_stmt(
            Expr::mut_write(
                x.clone(),
                Occurrence::mint(),
                Expr::binop(Expr::var(x.clone()), ADD, Expr::var(x.clone())),
            ),
            Expr::lit(Lit::Unit),
        );
        let out = run(accumulator(&x, body));
        let s = symbolic(&out);
        assert_eq!(s.matches("__read ^= x").count(), 1, "one binding: {s}");
        assert!(s.contains("__read + __read"), "both reads named: {s}");
    }

    /// Two reads A-normalization hoisted in one segment share one binder: the
    /// first binding is sealed and the second drops out as an alias of it.
    #[test]
    fn hoisted_reads_in_one_segment_share_a_binder() {
        let x = Name::fresh("x");
        let (first, second) = (Name::anf_temp(), Name::anf_temp());
        let body = Expr::let_in(
            TypedBinding::new_unannotated(first.clone(), Occurrence::mint()),
            Expr::var(x.clone()),
            Expr::let_in(
                TypedBinding::new_unannotated(second.clone(), Occurrence::mint()),
                Expr::var(x.clone()),
                Expr::tuple(vec![Expr::var(first), Expr::var(second)]),
            ),
        );
        let out = run(accumulator(&x, body));
        let s = symbolic(&out);
        assert_eq!(s.matches("^= x").count(), 1, "one binding: {s}");
        assert!(s.contains("(__anf, __anf)"), "both reads named: {s}");
        assert!(!s.contains("__read"), "no binder is minted: {s}");
    }

    /// A block's terminal read stays a bare reference — the position the tail rules
    /// read.
    #[test]
    fn a_terminal_read_is_left_alone() {
        let x = Name::fresh("x");
        let out = run(accumulator(&x, Expr::var(x.clone())));
        let s = symbolic(&out);
        assert!(!s.contains("__read"), "nothing to name: {s}");
    }

    /// `for r in xs: body` in statement position, over a fresh source.
    fn a_loop(body: Expr) -> Expr {
        Expr::expr_stmt(
            Expr::for_loop(
                Name::fresh("r"),
                Occurrence::mint(),
                Expr::var(Name::fresh("xs")),
                body,
            ),
            Expr::lit(Lit::Unit),
        )
    }

    /// A loop that never writes `x` reads it through one binding ahead of the
    /// loop, and a nested loop's read hoists past both.
    #[test]
    fn a_loop_reads_what_it_does_not_write_once() {
        let x = Name::fresh("x");
        let read = Expr::let_in(
            TypedBinding::new_unannotated(Name::fresh("y"), Occurrence::mint()),
            Expr::binop(Expr::var(x.clone()), ADD, lit(1)),
            Expr::lit(Lit::Unit),
        );
        let s = symbolic(&run(accumulator(&x, a_loop(a_loop(read)))));
        let binding = s
            .find("__read ^= x")
            .unwrap_or_else(|| panic!("one binding: {s}"));
        assert_eq!(s.matches("__read ^= x").count(), 1, "one binding: {s}");
        assert!(binding < s.find('≫').unwrap(), "ahead of both loops: {s}");
        assert!(s.contains("__read + 1"), "the read is named: {s}");
    }

    /// A loop that writes `x` reads it per iteration, through a binding inside
    /// the body.
    #[test]
    fn a_loop_that_writes_reads_per_iteration() {
        let x = Name::fresh("x");
        let s = symbolic(&run(accumulator(&x, a_loop(two_segments(&x)))));
        let first = s
            .find("__read ^= x")
            .unwrap_or_else(|| panic!("a binding: {s}"));
        assert!(first > s.find('λ').unwrap(), "inside the body: {s}");
    }

    /// With no type spelling a binder, unbinding restores the tree the phase was
    /// handed.
    #[test]
    fn unbinding_restores_the_input() {
        let x = Name::fresh("x");
        let input = accumulator(&x, two_segments(&x));
        let named = run(input.duplicate());
        assert_ne!(symbolic(&named), symbolic(&input));
        assert_eq!(symbolic(&unbind(named)), symbolic(&input));
    }
}
