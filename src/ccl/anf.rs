//! A-normalization: name every compound sub-expression via a fresh `Let`.
//!
//! Runs once, immediately after [`crate::ccl::uniquify`] and before
//! [`crate::ccl::infer::infer`]. Every position that is not already a `Let`'s
//! bound name gets one: a `BinOp`'s operands, an `Apply`'s argument, a
//! collection literal's elements, and so on are rewritten so that only an
//! atomic term — a literal, a variable other than a mutable one, a `Lambda`
//! value, a data-source or projection reference — occupies those positions.
//! This is the opposite of `src/ccl/design/ir.md`'s documented "Less normalized
//! than ANF" decision; this pass makes CCL strict ANF instead, and no later
//! pass undoes the shape wholesale. Individual bindings do go:
//! [`crate::ccl::inline`]'s read-once rule substitutes away an `AnfTemp` read
//! exactly once, so a pass that pattern-matches on such a definiens meets it
//! directly rather than through the binder.
//!
//! # The one exception: refinement predicates
//!
//! This pass never descends into a [`crate::ccl::Type`] value — not a
//! [`crate::ccl::TypedBinding::user_annotation`], not a `Cast`
//! target, not [`crate::ccl::TypedExpr::user_annotation`]. Refinement
//! predicates exist only inside `Type::Refinement`, so this keeps them
//! untouched with no special-case skip.
//!
//! A predicate acquires this pass's bindings anyway, later:
//! [`crate::ccl::inline`] substitutes a definiens carrying them into one, and
//! the copy whose single occurrence its read-once rule already moved into place
//! carries none, so one predicate reaches a comparison under two spellings.
//! `crate::ccl::ccl_utils::discharge_transparent_lets` takes the bindings back
//! out at both sites that compare predicates — the deficit rule in
//! `src/ccl/infer/solver/constrain.rs` and `refinement_discharged_by` in
//! `src/ccl/inline.rs`. Neither reads the two spellings as one predicate on its
//! own: equality is structural (`Refinement::PartialEq`), and the SMT encoder
//! (`src/ccl/infer/solver/smt.rs`) has no `Let` arm, reporting one as
//! unencodable.
//!
//! # A mutable-variable read is not atomic
//!
//! A reference to a mutable variable is a read, and a read denotes the value
//! the variable holds at the point it is performed. Every other atomic term
//! denotes the same value wherever it stands, which is what makes leaving one
//! in place free. A hoist moves the terms beside a read earlier, so the read is
//! performed after them: `(x, g(x))`, where `g` writes through a `Mut`
//! parameter, hoists the call and leaves the element reading `x` after the
//! write it was written before. So a read is named like a compound operand,
//! and its binding lands at the read's source position, in sequence with the
//! writes beside it. Which names are mutable is answered syntactically, by
//! [`crate::ccl::mut_scope`], since inference has not run.
//!
//! **Whether the binding is opaque is [`crate::ccl::mut_read`]'s to say.** That
//! pass cuts a block into read segments at its writes and seals one binding per
//! segment, so opacity is a property of the segment rather than of the read: a
//! binding sealed here would open a segment at every hoisted read.
//!
//! **Every chain is flattened onto the statement spine** ([`peel`]).
//! [`normalize`] seals the bindings an operand needed around that operand, and
//! an enclosing hoist would nest the seal inside its own definiens, where the
//! outer binding's type names a binder bound strictly inside the term it types.
//! The binding `mut_read` seals is opaque and is not discharged, so nested, that
//! type names a binder out of scope; a transparent binder is discharged, which
//! copies its definition into the type. So every chain is peeled and re-sealed
//! one level out.
//!
//! **An annotated `let` is peeled too.** Inference checks an annotation `𝑇`
//! against its definiens's type. A transparent binder left in the definiens is
//! discharged into that type, so a hoisted call `1 ▷ 𝑓` reaches the check as a
//! term the solver reads nothing from. Peeled onto the spine, the binder is in
//! scope at the check with its own refined type. A `=> 𝑇` output annotation
//! lowers to `let 𝑦 : 𝑇 = body in 𝑦` as the outermost term of a lambda body,
//! and is peeled the same way. `𝑇` names none of the temporaries peeled ahead of
//! it, so moving them changes no type, and
//! [`crate::ccl::opaque_output::annotated_result`] recognizes the annotation
//! behind them. The `Lambda` arm of [`normalize_node`] asserts the shape
//! survives.
//!
//! A **place** position holds the variable rather than its value, so the
//! mention there is not a read and stays where it stands
//! ([`atomize_place`]).
//!
//! **A read that reaches a predicate is renamed, not hoisted** ([`name_reads`]).
//! A comprehension's guards and sources become its cast's refinement predicate,
//! and a refined cast's target holds a copy of its value; this pass never
//! descends into a type, so a read there would put the variable in one. Each
//! such read is renamed to one binding per variable, placed ahead of the term,
//! in every copy at once. Neither term performs a write, so every read in it
//! denotes the value the variable holds where the term stands.
//!
//! # Five recognition contracts: positions a `Let` must never sit between
//!
//! Five shapes carry an external recognition contract: a later pass
//! pattern-matches directly on them, and a `Let` sealed between the wrapper
//! and the thing it wraps breaks that match silently rather than producing a
//! type error. Two of them need their hoisted bindings threaded past the
//! wrapper instead of sealed locally around the child that needed them — the
//! general treatment every other node kind gets from [`normalize`] and
//! [`atomize`]. The other three are not named at all.
//!
//! **The application spine.** A call with several parameters has one tuple argument.
//! `normalize_apply_spine` atomizes its components while keeping borrowed operands as
//! places, then threads their bindings around the call. Place checking sees the loans
//! and captured capabilities of that call together.
//!
//! **A statement's effect.** `MutWrite`, `For`, `Case`, `Feed` and `Define`
//! mean nothing except as the `expr` an `ExprStmt` sequences — `mut_elim`
//! recognizes each by pattern-matching an `ExprStmt`'s effect directly
//! (`mut_elim::rewrite` matches `for` loops by requiring `effect.node` to be
//! `TypedExprNode::For` verbatim, and a writing `if` or `match` by requiring it
//! to be a `Case`). Atomizing,
//! say, a `for` loop's compound iteration source and sealing the hoisted
//! `Let` around the `For` node — the way an ordinary operand is treated —
//! plants that `Let` as the `ExprStmt`'s `expr` field, wedged between the
//! `ExprStmt` and the `For` it no longer directly contains.
//! [`atomize_stmt_effect`] gives these kinds the same spine treatment
//! as `Apply`: `for i in [1, 2, 3]: body` becomes `let __anf = [1, 2, 3] in
//! for i in __anf: body`, the same shape a programmer gets by writing `xs =
//! [1, 2, 3]` ahead of the loop by hand, not a `Let` wedged inside the
//! `ExprStmt`.
//!
//! A statement-position `match` is the same shape one level along: its
//! scrutinee is the compound operand, and a `Let` sealed around the `Case`
//! leaves `mut_elim` unable to see the `Case` whose branches write. The
//! continuation then stays outside the branches and reads the mutable
//! variable at its entering value, so the write is lost.
//!
//! `Feed` and `Define` are recognized the same way and get the same
//! treatment. `mut_elim`'s `WriterWalk` walks a loop body, an unwrapped `with
//! begin():` block's included, expecting each statement's effect to be the
//! `Feed`; a binding sealed around one plants a `Let` in the effect slot it
//! does not see through. Threading the
//! binding past the `ExprStmt` reorders nothing — the feeds keep their
//! positions on the spine, which is what `channelize`'s outermost-first
//! collection reads — and it is the shape a programmer writing `tmp = e`
//! ahead of `out << tmp` gets.
//!
//! A loop that writes no mutable variable declared before it, `source ≫ (λ
//! target → body)`, is threaded as `For` is, for [`crate::ccl::mut_read`]
//! rather than `mut_elim`. A binding sealed inside the effect makes the loop a
//! nested block there, so the read of a variable that a loop around it does
//! not write moves inside that loop.
//!
//! **A refined `Cast`'s value.** `groupby(c, key)` lowers to
//! `cast({_ | __elem ▷ c ▷ key == __gb_k} ⤇ _, λ __gb_i → __gb_i ▷ c)`
//! (`crate::ccl::lower::exprs`'s `lower_groupby`), and the two `c` are one term
//! placed twice: inference dedups the predicate-side refinement against the
//! body-side one by structural equality. The predicate rides a type slot, which
//! this pass never descends into, so naming a sub-expression under the cast
//! rewrites the body copy alone — and the fresh uid each hoist mints means
//! normalizing the predicate copy too would still produce a second, unequal
//! name. The two copies then type at unrelated witnesses. So a refined cast's
//! value is left as lowering built it, but for its mutable-variable reads,
//! which are renamed in both copies at once (below); an unrefined one, carrying
//! no predicate to hold a copy, normalizes like any other operand.
//!
//! **A value-position `Case`'s scrutinee.** `match c[k]:` dispatches on a
//! *dependent* result — the checked lookup's codomain discharges its key
//! binder to the key — so the scrutinee's type spells the collection's own
//! binders. Naming the scrutinee makes lifting the `match`'s type past that
//! binder discharge the definiens into it, which carries those binders into a
//! type that then passes under them (`crate::ccl::subst`'s Barendregt check).
//! The scrutinee has one reader. The operand bindings it introduces sit outside
//! the `Case`, where its arms can refer to the same read snapshot. A
//! *statement*-position `Case` is the separate case above: its scrutinee is
//! atomized, with the binding threaded past the `ExprStmt` so `mut_elim` still
//! meets the `Case` directly.
//!
//! **A tupled builtin's argument.** `lookup?` takes its `(collection, key)`
//! pair as a *term*: a dependent codomain discharges its binder to the key
//! term, and `crate::ccl::infer::emit`'s `emit_apply` reads the key straight
//! off the `Tuple` node. A `Var` bound to a pair carries the pair's type
//! without being one, so naming the argument leaves that arm with nothing to
//! read through. [`atomize_tuple_elements`] atomizes the pair's elements in
//! place and leaves the `Tuple` where it stands.
//!
//! This keeps both spines flat by construction: this pass never wedges a
//! `Let` into either one to begin with. `flatten_spine` is a related but
//! distinct repair on the same statement shape — it un-nests a `MutWrite`
//! that later substitution (chiefly `inline`, which runs after this pass)
//! buried under a `Let` again, which this pass cannot prevent since it runs
//! before that substitution exists.

use crate::ccl::infer::solver::Closed;
use crate::ccl::infer::solver::Vars;
use crate::ccl::place::Place;
use std::collections::HashMap;

use crate::ccl::Duplicate;
use crate::ccl::Occurrence;
use crate::ccl::RecordEntry;
use crate::ccl::{
    BindingTransparency, Branch, Expr, Name, Type, TypedBinding, TypedExprNode,
    ccl_utils::is_free,
    mut_scope::{self, Muts, is_mut_var, under_params, with_storage},
    opaque_output::is_annotated_result,
    provenance::{self, Nature},
    subst::Subst,
};

/// A-normalize `expr`. See the module docs for what "atomic" means here and
/// the one exception (refinement predicates) and the five recognition
/// contracts (an application spine, a statement's effect, a refined cast's
/// value, a value-position `match`'s scrutinee, and a tupled builtin's
/// argument).
pub fn run(expr: Expr) -> Expr {
    // One recording covers every `Let`/`Var` this pass mints: they are all
    // the same kind of rewrite (hoisting a compound sub-expression into a
    // fresh binding), so nothing inside needs its own narrower scope.
    let root_id = expr.node_id();
    let out = {
        let _g = provenance::enter(root_id, "anf.hoist", Nature::Machinery);
        let mut expr = expr;
        crate::ccl::place::resolve_borrow_bindings(&mut expr);
        if raises_or_commits(&expr) {
            short_circuits_as_branches(&mut expr);
        }
        let muts = Muts::new();
        let normalized = normalize(expr, &muts);
        share_collection_reads(normalized)
    };
    #[cfg(debug_assertions)]
    debug_assert_flat_spines(&out);
    out
}

/// The substitution a diagnostic spells each A-normalization temp through: the term the temp
/// names.
///
/// A temp is a binder no program mentions. A type leaving a transparent temp's scope has the
/// temp discharged, so a type naming one was read inside the scope, and a message reporting it
/// would print the temp. Each definition is respelled through the temps bound around it first, so
/// no such temp is left in the range. An opaque temp is a read segment's, which
/// [`read_respelling`](crate::ccl::mut_read::read_respelling) spells as its variable. Like
/// `read_respelling`, this is for diagnostics only. It is applied before `read_respelling`,
/// because a temp's definition can name a read's binder.
pub fn temp_respelling(expr: &Expr, ids: crate::ccl::Ids) -> Subst {
    temp_respelling_in(&mut Closed::default(), expr, ids)
}

/// [`temp_respelling`] inside a typing run, of a tree that holds the run's variables, each read
/// through `solver`.
pub(crate) fn temp_respelling_in(vars: &mut dyn Vars, expr: &Expr, ids: crate::ccl::Ids) -> Subst {
    fn go(vars: &mut dyn Vars, expr: &Expr, env: &mut HashMap<Name, Expr>, ids: crate::ccl::Ids) {
        if let TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } = &expr.node
            && binding.name.is_anf_temp()
            && binding.transparency == BindingTransparency::Transparent
        {
            let mut definition =
                Subst::discharge_env_in_place_in(vars, (**bound_expr).copied(ids), env, ids);
            // A call the collection rule answers is its argument, as coalescing reads it.
            if let Some(collection) =
                crate::ccl::infer::solve::collection_rule_argument(&mut definition)
            {
                definition = collection;
            }
            // An inference error leaves the tree partly typed. A definition has its binder's
            // type, so the substitution keeps every occurrence typed.
            if matches!(definition.ty, Type::Hole) {
                definition.ty = binding.ty.clone();
            }
            env.insert(binding.name.clone(), definition);
        }
        expr.walk_children(|child| go(vars, child, env, ids));
    }
    let mut env = HashMap::new();
    go(vars, expr, &mut env, ids);
    Subst::discharging(&env, ids)
}

/// `e` with each temp that names a collection read an enclosing temp already names replaced by
/// that temp: `let 𝑡₂ = xs ▷ Iterable::elements` inside the body of
/// `let 𝑡₁ = xs ▷ Iterable::elements` is dropped, and its reads, the types holding it included,
/// read `𝑡₁`.
///
/// A comprehension's domain is refined by predicates that hold its source's temp. Two
/// comprehensions over one variable with one filter then state one domain, and a join of them
/// compares equal (`src/ccl/design/type-inference.md`, "A variable base takes a guarded bound"). Only
/// a read of an immutable variable by a trait that reads collections is shared: it is the
/// variable's value through one function, the same wherever it is evaluated. A mutable
/// variable's read depends on where it stands.
fn share_collection_reads(e: Expr) -> Expr {
    /// The variable and function of a collection read `𝑣 ▷ Trait::𝑓`, the key two reads share.
    fn collection_read(e: &Expr, mutable: &Muts) -> Option<(Name, smol_str::SmolStr)> {
        let TypedExprNode::Apply { function, argument } = &e.node else {
            return None;
        };
        let TypedExprNode::TraitFn {
            trait_, function, ..
        } = &function.node
        else {
            return None;
        };
        let TypedExprNode::Var(v) = &argument.node else {
            return None;
        };
        (trait_.reads_collections() && !mutable.contains(v)).then(|| (v.clone(), function.clone()))
    }
    fn go(mut e: Expr, named: &mut Vec<((Name, smol_str::SmolStr), Name)>, mutable: &Muts) -> Expr {
        if let TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } = &mut e.node
            && binding.name.is_anf_temp()
            && let Some(key) = collection_read(bound_expr, mutable)
        {
            if let Some((_, earlier)) = named.iter().find(|(k, _)| *k == key) {
                let renamed = Subst::rename(binding.name.clone(), earlier.clone()).apply_expr(body);
                return go(renamed, named, mutable);
            }
            named.push((key, binding.name.clone()));
            let taken = std::mem::take(&mut **body);
            **body = go(taken, named, mutable);
            named.pop();
            return e;
        }
        e.walk_children_mut(|c| *c = go(std::mem::take(c), named, mutable));
        e
    }
    let mutable = mut_scope::bound_in(&e);
    go(e, &mut Vec::new(), &mutable)
}

/// Whether `e` holds a `raise` or a `with begin():` block anywhere.
fn raises_or_commits(e: &Expr) -> bool {
    matches!(
        e.node,
        TypedExprNode::Raise { .. } | TypedExprNode::Begin { .. }
    ) || e.any_child(raises_or_commits)
}

/// Make each `𝑎 and 𝑏` and `𝑎 or 𝑏` whose `𝑏` is compound an `if` with `𝑏` as a branch.
///
/// `𝑏` is evaluated only where `𝑎` decides it is, and A-normalization would name it ahead of
/// the operator, evaluating it everywhere. That changes nothing a pure `𝑏` denotes, so it is
/// done only in a tree that raises or commits a transaction. There `𝑏` may hold a call that
/// raises (`docs/chl-spec.md`, "Exceptions") or one whose transaction commits only where `𝑏`
/// runs (`docs/chl-spec.md`, "3.5 Short-circuit `not`, `and`, `or`"). Inlining puts such a
/// call's block where the call stands, so a `𝑏` named ahead of the operator would commit at
/// every position the statement runs at.
fn short_circuits_as_branches(e: &mut Expr) {
    e.walk_children_mut(short_circuits_as_branches);
    let TypedExprNode::BinOp {
        op:
            crate::ccl::BinOpKind::BoolLogic(
                logic @ (crate::ccl::LogicKind::And | crate::ccl::LogicKind::Or),
            ),
        right,
        ..
    } = &e.node
    else {
        return;
    };
    if matches!(right.node, TypedExprNode::Var(_) | TypedExprNode::Lit(_)) {
        return;
    }
    let logic = *logic;
    let TypedExprNode::BinOp { left, right, .. } =
        std::mem::replace(&mut e.node, TypedExprNode::Error)
    else {
        unreachable!("matched above")
    };
    let literal = |b: bool| Expr::lit(crate::ccl::Lit::Bool(b));
    let (then, otherwise) = match logic {
        crate::ccl::LogicKind::And => (*right, literal(false)),
        _ => (literal(true), *right),
    };
    e.node = TypedExprNode::Case {
        scrutinee: None,
        branches: vec![
            Branch {
                pattern: None,
                guard: *left,
                body: then,
            },
            Branch {
                pattern: None,
                guard: literal(true),
                body: otherwise,
            },
        ],
        refuted: Default::default(),
    };
}

/// Is `e` already atomic — safe to leave directly in a position ANF requires
/// be atomic, with no further `let`-binding?
///
/// A reference to a **mutable variable** is not: it is a read, and a read
/// denotes the value the variable holds at the point it is performed. Left in
/// place, it is performed wherever the position it sits in ends up being
/// evaluated — after every binding this pass hoists out from beside it, which
/// is to say after any write those perform. Naming it puts the read back at its
/// source position, in sequence with the writes around it.
fn is_atomic(e: &Expr, muts: &Muts) -> bool {
    if is_mut_var(e, muts) {
        return false;
    }
    match &e.node {
        TypedExprNode::Lit(_)
        | TypedExprNode::Borrow(_)
        | TypedExprNode::Var(_)
        | TypedExprNode::Source(..)
        | TypedExprNode::LoadFrom(_)
        | TypedExprNode::Proj(_)
        | TypedExprNode::Defer
        | TypedExprNode::Abstract
        | TypedExprNode::Builtin(_)
        | TypedExprNode::TraitFn { .. }
        | TypedExprNode::Lambda { .. } => true,
        // A reading is named where it is evaluated: a copy of the call would be a second
        // reading, where a copy of the name is the same one.
        // An unresolved method stands for one of its candidate references, each an atom,
        // and inference resolves it only where it is an application's function.
        TypedExprNode::Method { .. } => true,
        // A comprehension is atomic when the term it encodes to is — which is
        // the unfiltered shape, one `Lambda`
        // ([`crate::ccl::comprehension::encodes_to_lambda`]). Deciding it on the
        // encoding rather than on the node keeps a comprehension named in
        // exactly the operand positions its encoding would be, which is what a
        // dependent source needs: a `Σ`-typed collection bound by a `let` puts
        // its witness out of scope at every use of the binder.
        TypedExprNode::Comprehension { generators, .. } => {
            crate::ccl::comprehension::encodes_to_lambda(generators)
        }
        _ => false,
    }
}

/// [`is_atomic`] with no mutable variable in scope: whether a term is named where it stands, for
/// a binding the comprehension phase makes after this pass has run (`crate::ccl::comprehension`).
pub(crate) fn is_atomic_term(e: &Expr) -> bool {
    is_atomic(e, &Muts::new())
}

/// Normalize `e` in a "tail" position — one that is already going to be
/// consumed by an existing binder or sealed scope (a `Let`/`MutDecl` body, a
/// `Lambda`/`Case`-branch body, `For`/`Begin` bodies, `ExprStmt`'s own `expr`
/// and `body`). Self-contained: any bindings `e`'s children need are
/// collected via [`atomize`] and sealed immediately around `e`'s own
/// reconstruction via [`let_chain`], so the result never needs anything
/// hoisted further outward — except when `e` is an `Apply`, handled by
/// [`normalize_apply_spine`] for the reason in the module docs.
///
/// A `let` and a statement go to functions of their own ([`normalize_let`],
/// [`normalize_expr_stmt`]). A statement sequence is a chain of them, so this recursion runs
/// once per statement, and [`normalize_node`]'s frame, which holds every other node's locals,
/// would otherwise be paid at each: a program of a few dozen statements overflows a test
/// thread's stack in a debug build.
fn normalize(e: Expr, muts: &Muts) -> Expr {
    // One stack frame per node over the whole tree; grow on demand, as the other
    // pass-level walks do.
    crate::util::ensure_sufficient_stack(|| match &e.node {
        TypedExprNode::Let { .. } => normalize_let(e, muts),
        TypedExprNode::ExprStmt { .. } => normalize_expr_stmt(e, muts),
        _ => normalize_node(e, muts),
    })
}

/// Rebuild `node` with `e`'s id, type, annotation and site. Lowering pre-stamps some nodes'
/// `ty`/`user_annotation` before inference runs (e.g. a `for`-loop's `Compose` carries a
/// `Type::data_fun(Hole, Hole)` kind stamp inference reads at `infer::emit`), and
/// `Expr::preserve` alone sets both to `Hole`/`None`.
fn rebuilt_as(
    id: provenance::NodeId,
    ty: Type,
    annotation: Option<Type>,
    site: Option<std::rc::Rc<crate::ccl::site::Site>>,
    node: TypedExprNode,
) -> Expr {
    let mut out = Expr::preserve(id, node).with_ty(ty);
    out.user_annotation = annotation;
    out.site = site;
    out
}

/// [`normalize`] of a `let`. A read sealed in the definiens moves ahead of the `let`
/// ([`peel`]): the binding's type is refined by its definiens, and a read binder sealed inside
/// it is opaque, so the type would name a binder out of scope at every use.
fn normalize_let(e: Expr, muts: &Muts) -> Expr {
    let id = e.node_id();
    let Expr {
        node:
            TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            },
        ty,
        user_annotation,
        site,
        ..
    } = e
    else {
        unreachable!("`normalize` dispatches only a `let` here")
    };
    let bound_expr = normalize(*bound_expr, muts);
    let (binds, bound_expr) = peel(bound_expr);
    let inner = if binding.parameter_mode == crate::ccl::place::ParameterMode::Borrow {
        under_params(muts, std::slice::from_ref(&binding))
    } else {
        std::borrow::Cow::Borrowed(muts)
    };
    let body = normalize(*body, &inner);
    let_chain(
        binds,
        rebuilt_as(
            id,
            ty,
            user_annotation,
            site,
            TypedExprNode::Let {
                binding,
                bound_expr: Box::new(bound_expr),
                body: Box::new(body),
            },
        ),
    )
}

/// [`normalize`] of a statement: its effect's bindings ([`atomize_stmt_effect`]) seal around it.
fn normalize_expr_stmt(e: Expr, muts: &Muts) -> Expr {
    let id = e.node_id();
    let Expr {
        node: TypedExprNode::ExprStmt { expr, body },
        ty,
        user_annotation,
        site,
        ..
    } = e
    else {
        unreachable!("`normalize` dispatches only a statement here")
    };
    let (binds, expr) = atomize_stmt_effect(*expr, muts);
    let body = normalize(*body, muts);
    let_chain(
        binds,
        rebuilt_as(
            id,
            ty,
            user_annotation,
            site,
            TypedExprNode::ExprStmt {
                expr: Box::new(expr),
                body: Box::new(body),
            },
        ),
    )
}

/// [`normalize`] of every node but a `let` and a statement.
fn normalize_node(e: Expr, muts: &Muts) -> Expr {
    let id = e.node_id();
    let ty = e.ty.clone();
    let annotation = e.user_annotation.clone();
    let site = e.site.clone();
    let rebuild = move |node: TypedExprNode| -> Expr {
        rebuilt_as(id, ty.clone(), annotation.clone(), site.clone(), node)
    };
    match e.node {
        // A comprehension is still in surface form here —
        // `crate::ccl::comprehension` turns it into the `cast`/`λ`/`▷`
        // encoding after this pass — so each part normalizes at the position
        // it will occupy.
        //
        // **A guard that becomes a predicate is never normalized.** A guard becomes the
        // refinement predicate of the cast `crate::ccl::comprehension` emits, and a generator
        // source is copied into that same predicate, so both reach a type slot — the position
        // the `Cast` arm's rule is about, and one this pass never descends into. A binding
        // sealed inside either would stand inside a predicate, where it names a binder the
        // type around it does not bind.
        //
        // A filtered comprehension's sources are the exception: each is normalized and bound
        // ahead of the comprehension (`bind_sources_ahead`), so the predicate names the binding
        // instead of carrying a copy of the source. A source that reads an earlier generator's
        // binder stays where it is, since a binding ahead of the comprehension cannot name it.
        //
        // The element becomes the per-element lambda's body and normalizes
        // exactly as a `Lambda` body does.
        //
        // Nothing hoists out of a guard or the element: a generator's target scopes over its
        // guards, every later generator, and the element, and the element's own bindings seal
        // around it.
        TypedExprNode::Comprehension {
            mut generators,
            element,
        } => {
            // A guard or source that reads an enclosing mutable variable reads it
            // through a binding ahead of the comprehension, so the predicate both
            // reach names a binder instead of the variable. One binding per
            // variable suffices: the comprehension performs no write, so every read
            // in it denotes the value the variable holds where the comprehension
            // stands.
            // An `await_final` there names the variable without reading it, so the whole
            // await is bound instead, and its value is what the binder holds.
            let mut awaits = Vec::new();
            let mut reads = Vec::new();
            for generator in &mut generators {
                name_awaits(&mut generator.iter, muts, &mut awaits);
                name_reads(&mut generator.iter, muts, &mut reads);
                for guard in &mut generator.guards {
                    name_awaits(guard, muts, &mut awaits);
                    name_reads(guard, muts, &mut reads);
                }
            }
            let sources = bind_sources_ahead(&mut generators, muts);
            // Under **no** mutable variables: a comprehension is a map, so its
            // element is evaluated once per source position with no write in
            // between, and a read of an enclosing mutable variable denotes one
            // value throughout. The hoist a read gets elsewhere exists to keep
            // it in sequence with the writes beside it, and here there are
            // none.
            let element = normalize(*element, &Muts::new());
            let mut bindings = awaits;
            bindings.extend(read_bindings(reads));
            bindings.extend(sources);
            let_chain(
                bindings,
                rebuild(TypedExprNode::Comprehension {
                    generators,
                    element: Box::new(element),
                }),
            )
        }
        TypedExprNode::Borrow(place) => {
            let (binds, place) = atomize_place_operands(place, muts);
            let_chain(binds, rebuild(TypedExprNode::Borrow(place)))
        }
        TypedExprNode::Lit(_)
        | TypedExprNode::Var(_)
        | TypedExprNode::Source(..)
        | TypedExprNode::LoadFrom(_)
        | TypedExprNode::Reading(_)
        | TypedExprNode::Proj(_)
        | TypedExprNode::Defer
        | TypedExprNode::Abstract
        | TypedExprNode::Builtin(_)
        | TypedExprNode::TraitFn { .. } => e,

        // A statement lowering failed in, which inference reads as one
        // (`TypedExprNode::Error`).
        TypedExprNode::Error => e,

        TypedExprNode::Apply { .. } => {
            let (binds, spine) = normalize_apply_spine(e, muts);
            let_chain(binds, spine)
        }

        TypedExprNode::Lambda { params, body } => {
            let inner = under_params(muts, &params);
            let annotated = is_annotated_result(&body);
            let body = normalize(*body, &inner);
            debug_assert!(
                !annotated || is_annotated_result(&body),
                "anf: a lambda body's output annotation must stay its outermost term \
                 after the temporaries peeled ahead of it, got a {}",
                body.node.kind_name()
            );
            rebuild(TypedExprNode::Lambda {
                body: Box::new(body),
                params,
            })
        }

        TypedExprNode::Member { .. } => {
            unreachable!(
                "a Member reached A-normalization; it stands only in a refinement predicate"
            )
        }

        TypedExprNode::Cast { value, target } => {
            // **The third recognition contract: a refined cast's value is
            // copied into its own target.** `groupby(c, key)` lowers to
            // `cast({_ | __elem ▷ c ▷ key == __gb_k} ⤇ _, λ __gb_i → __gb_i ▷
            // c)` (`crate::ccl::lower::exprs`'s `lower_groupby`), and the two
            // `c` are one term placed twice: inference dedups the
            // predicate-side refinement against the body-side one by structural
            // equality. The predicate rides a type slot, which this pass never
            // descends into, so naming a sub-expression here would rewrite the
            // body copy alone — and the fresh uid each hoist mints means
            // running this pass on the predicate copy too would still produce a
            // second, unequal name. The two copies then type at unrelated
            // witnesses.
            //
            // So a refined cast's value is left as it stands, but for its reads
            // of mutable variables: those are renamed in both copies at once
            // ([`name_reads`]), so the predicate names a binder instead of the
            // variable. Only an unrefined cast — re-viewing a value at a kind,
            // carrying no predicate to hold a copy — normalizes like any other
            // operand.
            if target.carries_refinement() {
                let mut cast = rebuild(TypedExprNode::Cast { value, target });
                let mut reads = Vec::new();
                name_reads(&mut cast, muts, &mut reads);
                return let_chain(read_bindings(reads), cast);
            }
            let (binds, value) = atomize(*value, muts);
            let_chain(
                binds,
                rebuild(TypedExprNode::Cast {
                    value: Box::new(value),
                    target,
                }),
            )
        }

        TypedExprNode::BinOp {
            left,
            op,
            right,
            obligation,
        } => {
            let (mut binds, left) = atomize(*left, muts);
            let (right_binds, right) = atomize(*right, muts);
            binds.extend(right_binds);
            let_chain(
                binds,
                rebuild(TypedExprNode::BinOp {
                    left: Box::new(left),
                    op,
                    right: Box::new(right),
                    obligation,
                }),
            )
        }

        TypedExprNode::UnaryOp(op, operand, obligation) => {
            let (binds, operand) = atomize(*operand, muts);
            let_chain(
                binds,
                rebuild(TypedExprNode::UnaryOp(op, Box::new(operand), obligation)),
            )
        }

        TypedExprNode::Aggregate { input, kind } => {
            let (binds, input) = atomize(*input, muts);
            let_chain(
                binds,
                rebuild(TypedExprNode::Aggregate {
                    input: Box::new(input),
                    kind,
                }),
            )
        }

        TypedExprNode::List(elts) => {
            let (binds, elts) = atomize_list(elts, muts);
            let_chain(binds, rebuild(TypedExprNode::List(elts)))
        }

        TypedExprNode::Tuple(elts) => {
            let (binds, elts) = atomize_list(elts, muts);
            let_chain(binds, rebuild(TypedExprNode::Tuple(elts)))
        }

        TypedExprNode::Arguments(elts) => {
            let (binds, elts) = atomize_list(elts, muts);
            let_chain(binds, rebuild(TypedExprNode::Arguments(elts)))
        }

        // Lowering builds both of these directly (a `for` loop desugars to
        // `Compose([source, Lambda(...)])`; `++` lowers straight to
        // `Copair`), so both reach this pass, not only post-inference
        // passes' own mints of them. Each element is a function/collection
        // value in its own right, atomized like any other list of operands.
        TypedExprNode::Compose(elts) => {
            let (binds, elts) = atomize_list(elts, muts);
            let_chain(binds, rebuild(TypedExprNode::Compose(elts)))
        }

        TypedExprNode::Copair(elts) => {
            let (binds, elts) = atomize_list(elts, muts);
            let_chain(binds, rebuild(TypedExprNode::Copair(elts)))
        }

        TypedExprNode::Record(fields) => {
            let mut binds = Vec::new();
            let mut out = Vec::with_capacity(fields.len());
            for RecordEntry {
                label,
                label_occurrence,
                value,
            } in fields
            {
                let (value_binds, value) = atomize(value, muts);
                binds.extend(value_binds);
                out.push(RecordEntry {
                    label,
                    label_occurrence,
                    value,
                });
            }
            let_chain(binds, rebuild(TypedExprNode::Record(out)))
        }

        // The candidates are references, already atoms.
        node @ TypedExprNode::Method { .. } => rebuild(node),

        TypedExprNode::VariantCtor {
            tag_occurrence,
            tag,
            payload,
        } => {
            let (binds, payload) = atomize(*payload, muts);
            let_chain(
                binds,
                rebuild(TypedExprNode::VariantCtor {
                    tag_occurrence,
                    tag,
                    payload: Box::new(payload),
                }),
            )
        }

        // A constructor's payload is an operand like a tagged variant's. The payload of a
        // constructor of several parameters is the tuple of them, which stays where it stands,
        // its parameters' annotations what discharged its refinements.
        TypedExprNode::NominalCtor {
            decl,
            ctor,
            payload,
        } => {
            let (binds, payload) = atomize_tuple_elements(*payload, muts);
            let_chain(
                binds,
                rebuild(TypedExprNode::NominalCtor {
                    decl,
                    ctor,
                    payload: Box::new(payload),
                }),
            )
        }

        TypedExprNode::Feed {
            name_occurrence,
            name,
            value,
            row,
            site,
        } => {
            let (binds, value) = atomize(*value, muts);
            let_chain(
                binds,
                rebuild(TypedExprNode::Feed {
                    name_occurrence,
                    name,
                    value: Box::new(value),
                    row,
                    site,
                }),
            )
        }

        TypedExprNode::Define {
            name_occurrence,
            name,
            value,
        } => {
            let (binds, value) = atomize(*value, muts);
            let_chain(
                binds,
                rebuild(TypedExprNode::Define {
                    name_occurrence,
                    name,
                    value: Box::new(value),
                }),
            )
        }

        TypedExprNode::MutWrite { place, value } => {
            let (mut binds, place) = atomize_place_operands(place, muts);
            let (value_binds, value) = atomize(*value, muts);
            binds.extend(value_binds);
            let_chain(
                binds,
                rebuild(TypedExprNode::MutWrite {
                    place,
                    value: Box::new(value),
                }),
            )
        }

        TypedExprNode::Let { .. } | TypedExprNode::ExprStmt { .. } => {
            unreachable!("`normalize` dispatches a `let` and a statement to their own functions")
        }

        // Each definition is a function, a value with nothing to float out of it.
        TypedExprNode::DefGroup { bindings, body } => rebuild(TypedExprNode::DefGroup {
            bindings: bindings
                .into_iter()
                .map(|(b, def)| (b, normalize(def, muts)))
                .collect(),
            body: Box::new(normalize(*body, muts)),
        }),

        TypedExprNode::LetType { .. } => {
            unreachable!("uniquify removes every `LetType`")
        }
        TypedExprNode::Run { .. } => unreachable!("linking expands every `Run`"),
        TypedExprNode::MutDecl {
            storage,
            binding,
            init,
            body,
        } => {
            let inner = with_storage(muts, &binding, storage);
            rebuild(TypedExprNode::MutDecl {
                storage,
                init: Box::new(normalize(*init, muts)),
                body: Box::new(normalize(*body, &inner)),
                binding,
            })
        }

        // Reached only when a `For` sits somewhere other than an `ExprStmt`'s
        // effect (e.g. a bare `Case` branch body) — the common case, `For`
        // directly under `ExprStmt`, goes through `atomize_stmt_effect`
        // instead, which threads `iter`'s hoisted bindings past the
        // `ExprStmt` rather than sealing them here. See the module docs.
        TypedExprNode::For {
            position,
            target,
            iter,
            body,
        } => {
            let (binds, iter) = atomize(*iter, muts);
            let_chain(
                binds,
                rebuild(TypedExprNode::For {
                    position,
                    target,
                    iter: Box::new(iter),
                    body: Box::new(normalize(*body, muts)),
                }),
            )
        }

        TypedExprNode::Begin {
            domain,
            body,
            commits_on,
        } => rebuild(TypedExprNode::Begin {
            domain,
            body: Box::new(normalize(*body, muts)),
            commits_on,
        }),

        TypedExprNode::Case {
            scrutinee,
            branches,
            refuted,
        } => {
            // Keep the scrutinee itself in place, and move the operand bindings its
            // normalization introduced in front of the case, so the arms read the
            // snapshot the scrutinee's type names. The writer's rewrite to a guard-`Case`
            // (`ccl_utils::tag_case_to_guard_case`) substitutes the scrutinee into each
            // arm. A read left inside the scrutinee would then run after a write the arm
            // makes to the collection it reads.
            let (binds, scrutinee) = match scrutinee {
                Some(scrutinee) => {
                    let (binds, scrutinee) = peel(normalize(*scrutinee, muts));
                    (binds, Some(Box::new(scrutinee)))
                }
                None => (Vec::new(), None),
            };
            let branches = branches
                .into_iter()
                .map(|branch| Branch {
                    pattern: branch.pattern,
                    guard: normalize(branch.guard, muts),
                    body: normalize(branch.body, muts),
                })
                .collect();
            let_chain(
                binds,
                rebuild(TypedExprNode::Case {
                    scrutinee,
                    branches,
                    refuted,
                }),
            )
        }

        // A raised value is evaluated where the `raise` stands, and each block of a `try` is a
        // scope of its own, as a branch body is.
        TypedExprNode::Raise { value } => rebuild(TypedExprNode::Raise {
            value: Box::new(normalize(*value, muts)),
        }),
        TypedExprNode::Try { body, handlers } => rebuild(TypedExprNode::Try {
            body: Box::new(normalize(*body, muts)),
            handlers: handlers
                .into_iter()
                .map(|h| crate::ccl::expr::Handler {
                    body: normalize(h.body, muts),
                    ..h
                })
                .collect(),
        }),

        TypedExprNode::LetRec { .. }
        | TypedExprNode::Transact { .. }
        | TypedExprNode::DisjointJoin(_)
        | TypedExprNode::Realized { .. } => unreachable!(
            "anf: {} cannot appear before inference — it is introduced by a \
             post-inference pass (lambda_elim, mut_elim/transact_phase, or planning)",
            e.node.kind_name()
        ),
    }
}

/// **Every comprehension's sources are bound ahead of it**, as the bindings returned. Its domain
/// is its sources' projections, `σ(source)`, which stand outside the comprehension's lambda, so
/// a source named inside it would be named out of the domain's scope. A filtered
/// comprehension's encoding is also a refined cast whose predicate reads each source, so a
/// source left in place is copied into the predicate, and a source that is itself a filtered
/// comprehension carries a copy of its own: the term doubles at each level of nesting. Bound
/// ahead, the predicate and the cast's value read one name. A source reading an earlier
/// generator's binder stays in place, since no binding ahead of the comprehension has that
/// binder in scope.
///
/// A function of its own rather than a part of [`normalize_node`]'s comprehension arm, whose
/// frame [`normalize`] pays at every node it reaches.
fn bind_sources_ahead(
    generators: &mut [crate::ccl::Generator],
    muts: &Muts,
) -> Vec<(TypedBinding, Expr)> {
    let mut sources = Vec::new();
    for k in 0..generators.len() {
        let reads_a_binder = generators[..k]
            .iter()
            .any(|earlier| is_free(&earlier.target.name, &generators[k].iter));
        if reads_a_binder {
            continue;
        }
        // The source's own bindings join the chain ahead as siblings ([`peel`]).
        let iter = std::mem::take(&mut generators[k].iter);
        let (binds, core) = peel(normalize(iter, muts));
        sources.extend(binds);
        generators[k].iter = if is_atomic(&core, muts) {
            core
        } else {
            let name = Name::anf_temp();
            let var_ref = temp_read(&name, &core);
            sources.push((
                TypedBinding::new_unannotated(name, Occurrence::mint()),
                core,
            ));
            var_ref
        };
    }
    sources
}

/// Replace every read of a mutable variable in `muts` within `e` by a reference to
/// that variable's binder in `reads`, adding one for a variable `reads` lacks.
///
/// For a term whose reads reach a refinement predicate before inference: a
/// comprehension's guard or source, which `crate::ccl::comprehension` places in
/// one, and a refined cast, whose target holds a copy of its value. The rename
/// reaches the predicates `e`'s types carry, so a cast's two copies stay equal.
/// Borrow operands and `await_final` operands retain their place identity.
/// Ordinary variable occurrences and quoted value terms become named reads.
fn name_reads(e: &mut Expr, muts: &Muts, reads: &mut Vec<(Name, Name)>) {
    let retains_place = |e: &Expr| {
        matches!(&e.node, TypedExprNode::Apply { function, .. }
                if matches!(&function.node, TypedExprNode::Builtin(op) if op.takes_cell_name()))
    };
    let memo = crate::ccl::ccl_utils::PredMemo::new();
    crate::ccl::ccl_utils::walk_nodes_mut(e, &memo, &|e| !retains_place(e), &mut |e| {
        let TypedExprNode::Var(name) = &mut e.node else {
            return false;
        };
        if !muts.contains(name) {
            return false;
        }
        let temp = match reads.iter().find(|(variable, _)| variable == name) {
            Some((_, temp)) => temp.clone(),
            None => {
                let temp = Name::anf_temp();
                reads.push((name.clone(), temp.clone()));
                temp
            }
        };
        *name = temp;
        true
    });
}

/// Replace each `await_final` of a mutable variable in `muts` within `e` by a reference to
/// a fresh binder, adding to `awaits` the binding of that binder to the await, for a term
/// [`name_reads`] names the reads of. The await's operand is the variable's place, which
/// no read may replace, and its value is an ordinary value.
fn name_awaits(e: &mut Expr, muts: &Muts, awaits: &mut Vec<(TypedBinding, Expr)>) {
    if let TypedExprNode::Apply { argument, function } = &e.node
        && matches!(
            function.node,
            TypedExprNode::Builtin(crate::ccl::Builtin::AwaitFinal)
        )
        && is_mut_var(argument, muts)
    {
        let temp = Name::anf_temp();
        let await_ = std::mem::replace(e, Expr::var(temp.clone()));
        awaits.push((
            TypedBinding::new_unannotated(temp, Occurrence::mint()),
            await_,
        ));
        return;
    }
    e.map_children(|mut child| {
        name_awaits(&mut child, muts, awaits);
        child
    });
}

/// The bindings [`name_reads`] collected, one read per variable, ahead of the term.
fn read_bindings(reads: Vec<(Name, Name)>) -> Vec<(TypedBinding, Expr)> {
    reads
        .into_iter()
        .map(|(variable, temp)| {
            (
                TypedBinding::new_unannotated(temp, Occurrence::mint()),
                Expr::var(variable),
            )
        })
        .collect()
}

/// The root is a declaration reference. Only the index terms are value operands.
fn atomize_place_operands(mut place: Place, muts: &Muts) -> (Vec<(TypedBinding, Expr)>, Place) {
    let mut binds = Vec::new();
    for key in place.operands_mut() {
        let (key_binds, atom) = atomize(std::mem::take(key), muts);
        binds.extend(key_binds);
        *key = atom;
    }
    (binds, place)
}

/// Normalize `e` and, if the result is not atomic, hoist it into one fresh
/// `let`-binding rather than sealing it locally — used at every position
/// that must itself be atomic (an operator's operands, a collection's
/// elements, an `Apply` argument, ...). Returns the bindings the caller must
/// wrap around its own reconstruction (via [`let_chain`]), plus the atomic
/// term to use in `e`'s original position.
fn atomize(e: Expr, muts: &Muts) -> (Vec<(TypedBinding, Expr)>, Expr) {
    let (mut binds, core) = peel(normalize(e, muts));
    if is_atomic(&core, muts) {
        return (binds, core);
    }
    let name = Name::anf_temp();
    let binding = TypedBinding::new_unannotated(name.clone(), Occurrence::mint());
    let var_ref = temp_read(&name, &core);
    binds.push((binding, core));
    (binds, var_ref)
}

/// A read of the temp `name` that binds `definition`. The read stands where the definition did
/// and denotes it, so it is minted under the definition's identity: an error at the read is an
/// error about the term the program wrote there.
fn temp_read(name: &Name, definition: &Expr) -> Expr {
    let _g = provenance::enter(definition.node_id(), "anf.temp_read", Nature::Machinery);
    Expr::var(name.clone())
}

/// Undo [`let_chain`] at the root of `e`: split the bindings this pass sealed
/// around a normalized operand back off, so the caller re-seals them one level
/// out, beside its own.
///
/// A sealed chain in a position about to be hoisted nests one binding's scope inside another's
/// definiens — `let __anf₂ = (let __anf₁ = x in __anf₁ ^+ 1)` — and inference refines a binding
/// by the term that computed it, so `__anf₂`'s type reads `{Int | __elem == __anf₁ + 1}`, naming
/// a binder bound inside the term it types. A read's binder is opaque, so the type keeps naming it
/// outside its scope, which the Barendregt check in [`crate::ccl::subst`] reports. A transparent
/// binder is replaced by its definition as the type leaves its scope, which copies the
/// definition into the type; a filtered comprehension's source already holds a copy of its own
/// source in its type, so the copy doubles at every level of nesting. Peeled, the two are
/// siblings on one spine and every type names its binders where they are in scope.
///
/// One exception is known: a nested `for` over a group's rows,
/// `[r for g in groupby(xs, \s -> s) for r in g]`, still leaves a type naming a temp outside its
/// scope. It is tracked in the vault as `type-checker-nested-for-over-a-groups-rows-out-of-scope`.
///
/// Only this pass's own binders are peeled ([`Name::is_anf_temp`]). A `let` the
/// program wrote, or a statement spine in a value position, is a block of its
/// own whose writes belong where they stand.
fn peel(mut e: Expr) -> (Vec<(TypedBinding, Expr)>, Expr) {
    let mut binds = Vec::new();
    loop {
        match &e.node {
            TypedExprNode::Let { binding, .. } if binding.name.is_anf_temp() => {}
            _ => return (binds, e),
        }
        let TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } = e.node
        else {
            unreachable!("matched immediately above")
        };
        binds.push((binding, *bound_expr));
        e = *body;
    }
}

/// Retain a whole mutable place in an explicit borrow or an `await_final` operand.
/// Ordinary arguments are value positions; [`atomize`] names their reads in source order.
fn atomize_place(e: Expr, muts: &Muts) -> (Vec<(TypedBinding, Expr)>, Expr) {
    if is_mut_var(&e, muts) {
        return (Vec::new(), e);
    }
    atomize(e, muts)
}

fn atomize_list(elts: Vec<Expr>, muts: &Muts) -> (Vec<(TypedBinding, Expr)>, Vec<Expr>) {
    let mut binds = Vec::new();
    let mut out = Vec::with_capacity(elts.len());
    for e in elts {
        let (e_binds, e) = atomize(e, muts);
        binds.extend(e_binds);
        out.push(e);
    }
    (binds, out)
}

/// Atomize the effect an `ExprStmt` carries — the same threading
/// [`normalize_apply_spine`] gives an `Apply` spine, for the same reason.
/// `MutWrite`, `For`, `Case`, `Feed` and `Define` are structural markers
/// `mut_elim` recognizes by pattern-matching an `ExprStmt`'s effect directly
/// (e.g. `mut_elim::rewrite`). Sealing a hoisted binding locally around one of
/// them — the way [`normalize`] treats an ordinary child — wedges a `Let`
/// between the `ExprStmt` and the marker, exactly the shape that match doesn't
/// see through. So their hoisted bindings thread past the whole `ExprStmt`
/// instead: `for i in [1,2,3]: ...` becomes `let __anf = [1,2,3] in for i in
/// __anf: ...` (matching what
/// a programmer gets from writing `xs = [1,2,3]` ahead of the loop by hand),
/// not `(let __anf = [1,2,3] in for i in __anf: ...); cont` wedged inside
/// the `ExprStmt`.
///
/// `Case`, `Feed` and `Define` carry the same contract and get the same treatment: `mut_elim`
/// requires the effect to be the writing `Case`, and its `WriterWalk` requires it to be the
/// `Feed`. Threading reorders nothing, because what moves is the hoisted
/// binding and not the statements: the feeds keep their spine positions, which is what
/// `channelize`'s outermost-first collection reads.
/// A feed-only loop's `Compose` is threaded too, for `crate::ccl::mut_read` (see its arm).
///
/// `mut_elim`'s `flatten_spine` leaves a `Feed`/`Define`-headed `ExprStmt`
/// chain nested for a different reason — reassociating there moves the
/// statements themselves, which would reorder the contributions.
///
/// Any other effect kind carries no recognition contract at all, so it too
/// falls back to [`normalize`] — sealing there is not just safe but
/// necessary, since a non-marker effect's own value may still be discarded
/// freely.
fn atomize_stmt_effect(expr: Expr, muts: &Muts) -> (Vec<(TypedBinding, Expr)>, Expr) {
    let id = expr.node_id();
    let ty = expr.ty.clone();
    let annotation = expr.user_annotation.clone();
    let site = expr.site.clone();
    let rebuild = move |node: TypedExprNode| -> Expr {
        let mut out = Expr::preserve(id, node).with_ty(ty.clone());
        out.user_annotation = annotation.clone();
        out.site = site.clone();
        out
    };
    match expr.node {
        TypedExprNode::MutWrite { place, value } => {
            let (mut binds, place) = atomize_place_operands(place, muts);
            let (value_binds, value) = atomize(*value, muts);
            binds.extend(value_binds);
            (
                binds,
                rebuild(TypedExprNode::MutWrite {
                    place,
                    value: Box::new(value),
                }),
            )
        }
        TypedExprNode::For {
            position,
            target,
            iter,
            body,
        } => {
            let (binds, iter) = atomize(*iter, muts);
            (
                binds,
                rebuild(TypedExprNode::For {
                    position,
                    target,
                    iter: Box::new(iter),
                    body: Box::new(normalize(*body, muts)),
                }),
            )
        }
        TypedExprNode::Case {
            scrutinee,
            branches,
            refuted,
        } => {
            let (binds, scrutinee) = match scrutinee {
                Some(scrutinee) => {
                    let (binds, scrutinee) = atomize(*scrutinee, muts);
                    (binds, Some(Box::new(scrutinee)))
                }
                None => (Vec::new(), None),
            };
            let branches = branches
                .into_iter()
                .map(|branch| Branch {
                    pattern: branch.pattern,
                    guard: normalize(branch.guard, muts),
                    body: normalize(branch.body, muts),
                })
                .collect();
            (
                binds,
                rebuild(TypedExprNode::Case {
                    scrutinee,
                    branches,
                    refuted,
                }),
            )
        }
        TypedExprNode::Feed {
            name_occurrence,
            name,
            value,
            row,
            site,
        } => {
            let (binds, value) = atomize(*value, muts);
            (
                binds,
                rebuild(TypedExprNode::Feed {
                    name_occurrence,
                    name,
                    value: Box::new(value),
                    row,
                    site,
                }),
            )
        }
        TypedExprNode::Define {
            name_occurrence,
            name,
            value,
        } => {
            let (binds, value) = atomize(*value, muts);
            (
                binds,
                rebuild(TypedExprNode::Define {
                    name_occurrence,
                    name,
                    value: Box::new(value),
                }),
            )
        }
        // A loop that writes no mutable variable declared before it, `source ≫ (λ target →
        // body)` (`Expr::for_loop`), is the statement `For` is. Its source's bindings thread past
        // the `ExprStmt` as `For`'s do. Sealed inside the effect, they make the loop a nested
        // block to `crate::ccl::mut_read`, so a loop around this one no longer reads a variable
        // it does not write once: this loop's body reads it per outer iteration
        // (`rows_filtered_on_a_mutable_variable_the_loop_does_not_write::case_2_under_two_loops`
        // in `tests/it/differential_interp.rs`).
        TypedExprNode::Compose(elts) => {
            let (binds, elts) = atomize_list(elts, muts);
            (binds, rebuild(TypedExprNode::Compose(elts)))
        }
        _ => (Vec::new(), normalize(expr, muts)),
    }
}

/// Wrap `tail` in `binds`, innermost binding last — `binds[0]` becomes the
/// outermost `let`, matching the left-to-right evaluation order every caller
/// above accumulates them in.
fn let_chain(binds: Vec<(TypedBinding, Expr)>, tail: Expr) -> Expr {
    binds.into_iter().rev().fold(tail, |body, (binding, def)| {
        // A binding is minted where its binder was: this pass's own temps where it hoisted them,
        // and the one lowering gives a group-by's collection at the group-by
        // (`crate::ccl::lower::exprs`'s `bind_grouped`), so an error at that binding points at
        // the call the program wrote.
        let _g = provenance::enter(binding.occurrence.id(), "anf.hoist", Nature::Machinery);
        Expr::let_in(binding, def, body)
    })
}

/// Is `head` a builtin whose argument is a tuple *term* rather than a tuple
/// *value* — the tupled-argument convention `lookup?` / `insert` /
/// `get_prev_txn` share (`src/ccl/ops.rs`, `Builtin::LookupChecked`)?
///
/// `crate::ccl::infer::emit`'s `emit_apply` reads the key straight off the
/// `Tuple` node, because a dependent codomain discharges its binder to the key
/// *term* and a `Var` bound to a pair carries the pair's type without being
/// one. Naming the pair would leave that arm with a `Var` it cannot read
/// through, so the tuple stays in place and only its elements are atomized.
/// `insert` and `get_prev_txn` are minted after this pass runs, so only
/// `lookup?` can reach here.
fn takes_its_argument_as_a_tuple_term(head: &Expr) -> bool {
    matches!(
        head.node,
        TypedExprNode::Builtin(crate::ccl::Builtin::LookupChecked)
    )
}

/// Atomize a tuple's elements in place, leaving the `Tuple` node itself
/// where it stands and threading the elements' bindings up to the caller.
/// Falls back to [`atomize`] when the argument is not a `Tuple` term, which
/// is the shape `emit_apply` diagnoses rather than one this pass repairs.
fn atomize_tuple_elements(e: Expr, muts: &Muts) -> (Vec<(TypedBinding, Expr)>, Expr) {
    if !matches!(e.node, TypedExprNode::Tuple(_)) {
        return atomize(e, muts);
    }
    let id = e.node_id();
    let ty = e.ty;
    let annotation = e.user_annotation;
    let TypedExprNode::Tuple(elts) = e.node else {
        unreachable!("guarded above")
    };
    let (binds, elts) = atomize_list(elts, muts);
    let mut out = Expr::preserve(id, TypedExprNode::Tuple(elts)).with_ty(ty);
    out.user_annotation = annotation;
    (binds, out)
}

/// Atomize `e`, a call's argument list ([`TypedExprNode::Arguments`]), in place: each argument
/// passes to one parameter, so the list stays where it stands with each argument atomized as an
/// operand ([`atomize`]). A mutable variable is read,
/// and its read is named in written order as any operand's is.
fn atomize_arguments(e: Expr, muts: &Muts) -> (Vec<(TypedBinding, Expr)>, Expr) {
    let id = e.node_id();
    let ty = e.ty;
    let annotation = e.user_annotation;
    let TypedExprNode::Arguments(elts) = e.node else {
        unreachable!("guarded above")
    };
    let mut binds = Vec::new();
    let mut out = Vec::with_capacity(elts.len());
    for elt in elts {
        let (elt_binds, elt) = atomize(elt, muts);
        binds.extend(elt_binds);
        out.push(elt);
    }
    let mut list = Expr::preserve(id, TypedExprNode::Arguments(out)).with_ty(ty);
    list.user_annotation = annotation;
    (binds, list)
}

/// Normalize an `Apply` spine as one unit: walk `function` through nested
/// `Apply`s to the head, atomizing the head and every argument, threading
/// every level's hoisted bindings up to the caller instead of sealing them
/// per level. See the module docs for why sealing per level is wrong here —
/// it would wedge a `Let` into an outer level's `function` position, which
/// `crate::ccl::infer::emit`'s spine walk cannot see through.
fn normalize_apply_spine(e: Expr, muts: &Muts) -> (Vec<(TypedBinding, Expr)>, Expr) {
    if !matches!(e.node, TypedExprNode::Apply { .. }) {
        // The spine bottoms out at a non-`Apply` head: atomize it like any
        // other value in a position that must be atomic (its own bindings,
        // if any, still thread up rather than sealing here).
        return atomize_place(e, muts);
    }
    let id = e.node_id();
    let ty = e.ty.clone();
    let annotation = e.user_annotation.clone();
    let site = e.site.clone();
    let TypedExprNode::Apply { function, argument } = e.node else {
        unreachable!("guarded above")
    };
    let (mut binds, function) = normalize_apply_spine(*function, muts);
    let (arg_binds, argument) = if takes_its_argument_as_a_tuple_term(&function) {
        atomize_tuple_elements(*argument, muts)
    } else if matches!(argument.node, TypedExprNode::Arguments(_)) {
        atomize_arguments(*argument, muts)
    } else if matches!(
        &function.node,
        TypedExprNode::Builtin(op) if op.takes_cell_name()
    ) {
        atomize_place(*argument, muts)
    } else {
        atomize(*argument, muts)
    };
    binds.extend(arg_binds);
    let mut rebuilt = Expr::preserve(
        id,
        TypedExprNode::Apply {
            function: Box::new(function),
            argument: Box::new(argument),
        },
    )
    .with_ty(ty);
    rebuilt.user_annotation = annotation;
    rebuilt.site = site;
    (binds, rebuilt)
}

/// Every `Apply`'s `function` position, if it recurses into another `Apply`,
/// must reach it directly — never through a `Let`/`MutDecl`/`ExprStmt`/
/// `Begin`/`Case`/`For` wrapper. [`normalize_apply_spine`]'s bindings-thread-
/// up design is what is supposed to guarantee this by construction; this
/// walks the pass's own output and fails loudly if it doesn't.
#[cfg(debug_assertions)]
fn debug_assert_flat_spines(e: &Expr) {
    // A refined `Cast`'s value is left exactly as lowering built it (see the
    // `Cast` arm), so this pass has no claim to make about the spines inside
    // it — a `Case`-headed application there is the shape lowering emits for a
    // conditional generator source. The assertion concerns wrappers this pass mints.
    if let TypedExprNode::Cast { target, .. } = &e.node
        && target.carries_refinement()
    {
        return;
    }
    if let TypedExprNode::Apply { function, .. } = &e.node {
        debug_assert!(
            !matches!(
                function.node,
                TypedExprNode::Let { .. }
                    | TypedExprNode::MutDecl { .. }
                    | TypedExprNode::ExprStmt { .. }
                    | TypedExprNode::Begin { .. }
                    | TypedExprNode::Case { .. }
                    | TypedExprNode::For { .. }
            ),
            "anf: a Let/statement wrapper reached an Apply's function position at {:?} — \
             borrowing calls must retain their complete application spine",
            function.node.kind_name()
        );
    }
    e.walk_children(debug_assert_flat_spines);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::Annotation;
    use crate::ccl::symbolic::symbolic;
    use crate::ccl::{ArithmeticKind, BaseType, BinOpKind, Lit, Type};

    const ADD: BinOpKind = BinOpKind::Arithmetic(ArithmeticKind::Add);
    const MUL: BinOpKind = BinOpKind::Arithmetic(ArithmeticKind::Mul);

    fn var(name: &str) -> Expr {
        Expr::var(Name::Raw(name.into()))
    }

    fn lit(n: i64) -> Expr {
        Expr::lit(Lit::int(n))
    }

    #[test]
    fn atomic_leaf_passes_through_unchanged() {
        let out = run(var("x"));
        assert_eq!(out, var("x"));
    }

    #[test]
    fn binop_names_compound_operand() {
        // (1 + 2) * x  ->  let __anf = 1 + 2 in __anf * x
        let e = Expr::binop(Expr::binop(lit(1), ADD, lit(2)), MUL, var("x"));
        let out = run(e);
        let TypedExprNode::Let {
            bound_expr, body, ..
        } = out.node
        else {
            panic!("expected a Let, got {:?}", out.node.kind_name());
        };
        assert_eq!(*bound_expr, Expr::binop(lit(1), ADD, lit(2)));
        let TypedExprNode::BinOp { left, right, .. } = body.node else {
            panic!("expected the body to be the BinOp");
        };
        assert!(is_atomic(&left, &Muts::new()));
        assert_eq!(*right, var("x"));
    }

    #[test]
    fn both_atoms_needs_no_binding() {
        let e = Expr::binop(var("a"), ADD, var("b"));
        let out = run(e.duplicate());
        assert_eq!(out, e);
    }

    #[test]
    fn multi_arg_call_keeps_one_flat_spine() {
        // f(a + b, c + d): both arguments are compound, so both get named,
        // but the two-level Apply spine stays directly nested throughout.
        let call = Expr::apply(
            Expr::binop(var("c"), ADD, var("d")),
            Expr::apply(Expr::binop(var("a"), ADD, var("b")), var("f")),
        );
        let out = run(call);

        // Peel two `Let`s.
        let TypedExprNode::Let { body: b1, .. } = out.node else {
            panic!("expected outer Let");
        };
        let TypedExprNode::Let { body: b2, .. } = b1.node else {
            panic!("expected inner Let");
        };
        // What's left must be one flat two-level Apply spine of atoms: no
        // Let/ExprStmt/etc. wedged between the two levels.
        let TypedExprNode::Apply { function, argument } = b2.node else {
            panic!("expected the outer Apply");
        };
        assert!(
            is_atomic(&argument, &Muts::new()),
            "outer argument must be atomic"
        );
        let TypedExprNode::Apply {
            function: head,
            argument: inner_arg,
        } = function.node
        else {
            panic!("function position must still be a directly-nested Apply, not a Let");
        };
        assert!(is_atomic(&head, &Muts::new()));
        assert!(is_atomic(&inner_arg, &Muts::new()));
    }

    #[test]
    fn lambda_is_atomic_as_a_value() {
        let lam = Expr::lambda(
            Name::Raw("x".into()),
            Occurrence::mint(),
            Type::Hole,
            var("x"),
        );
        let e = Expr::apply(lam.duplicate(), var("map"));
        let out = run(e);
        // The lambda argument needs no naming; it stays inline.
        let TypedExprNode::Apply { argument, .. } = out.node else {
            panic!("expected Apply");
        };
        assert!(is_atomic(&argument, &Muts::new()));
    }

    /// `x := 0` over `body`, with `x` a mutable `Int`.
    fn accumulator(name: &Name, body: Expr) -> Expr {
        Expr::mut_decl(
            name.clone(),
            Occurrence::mint(),
            Type::mutable(Type::Hole, Type::Base(BaseType::Int)),
            lit(0),
            body,
        )
    }

    /// A read beside a hoisted sibling: the tuple's first element is a read and
    /// its second is a call, so the read is named ahead of the call rather than
    /// left to be performed after it.
    #[test]
    fn a_read_is_named_ahead_of_a_hoisted_sibling() {
        let x = Name::fresh("x");
        let call = Expr::apply(Expr::var(x.clone()), var("f"));
        let out = run(accumulator(
            &x,
            Expr::tuple(vec![Expr::var(x.clone()), call]),
        ));
        let s = symbolic(&out);
        assert!(
            s.contains("__anf = x") && s.contains("(__anf, __anf)"),
            "the read is named ahead of the call: {s}"
        );
        assert!(
            s.find("= x").unwrap() < s.find("▷ f").unwrap(),
            "the read is performed before the call: {s}"
        );
    }

    /// `λ p → let y : Int = (x, x ▷ f) in y`: the read of `x` is named ahead of
    /// the call, both are peeled onto the spine ahead of `y`, and the annotated
    /// `let` is the lambda body's term after them.
    #[test]
    fn a_read_is_peeled_ahead_of_an_annotated_result() {
        let x = Name::fresh("x");
        let y = Name::fresh("y");
        let call = Expr::apply(Expr::var(x.clone()), var("f"));
        let body = Expr::let_in(
            TypedBinding::new_annotated(
                y.clone(),
                Occurrence::mint(),
                Annotation::new(Type::Base(BaseType::Int), Occurrence::mint()),
            ),
            Expr::tuple(vec![Expr::var(x.clone()), call]),
            Expr::var(y),
        );
        let out = run(accumulator(
            &x,
            Expr::lambda(Name::fresh("p"), Occurrence::mint(), Type::Hole, body),
        ));
        let TypedExprNode::MutDecl { body, .. } = &out.node else {
            panic!("expected the MutDecl, got {}", out.node.kind_name());
        };
        let TypedExprNode::Lambda { body, .. } = &body.node else {
            panic!("expected the Lambda, got {}", body.node.kind_name());
        };
        assert!(
            is_annotated_result(body),
            "the annotation follows the peeled temporaries: {}",
            symbolic(body)
        );
        let s = symbolic(body);
        let annotated =
            crate::ccl::opaque_output::annotated_result(body).expect("the annotated let survives");
        assert!(
            symbolic(annotated).starts_with("let y = (__anf, __anf)"),
            "the definiens is atomic: {s}"
        );
        assert!(
            s.contains("__anf = x") && s.find("= x").unwrap() < s.find("▷ f").unwrap(),
            "the read is named ahead of the call, both ahead of the annotation: {s}"
        );
    }

    /// A borrow preserves its place while an ordinary argument names a value read.
    #[test]
    fn a_borrow_in_an_argument_position_stays_bare() {
        let x = Name::fresh("x");
        let out = run(accumulator(
            &x,
            Expr::apply(
                Expr::borrow(Place::whole(x.clone(), Occurrence::mint())),
                var("g"),
            ),
        ));
        let s = symbolic(&out);
        assert!(!s.contains("__anf"), "nothing is named: {s}");
    }

    #[test]
    fn a_value_case_keeps_its_scrutinee_and_its_guards_in_place() {
        let scrutinee = Expr::binop(var("a"), ADD, var("b"));
        let guard = Expr::binop(var("c"), ADD, var("d"));
        let branch = Branch {
            pattern: None,
            guard,
            body: lit(1),
        };
        let case = Expr::new(TypedExprNode::Case {
            scrutinee: Some(Box::new(scrutinee.duplicate())),
            branches: vec![branch],
            refuted: Default::default(),
        });
        let out = run(case);
        let TypedExprNode::Case {
            scrutinee: out_scrutinee,
            branches,
            ..
        } = out.node
        else {
            panic!("expected the Case with no Let around it");
        };
        // The scrutinee stays where it stands — see the `Case` arm for the
        // dependent-result shape naming it breaks.
        assert_eq!(**out_scrutinee.as_ref().unwrap(), scrutinee);
        // The guard's own compound structure is untouched here — a genuinely
        // compound guard would itself normalize into a local Let, still
        // sitting inside this one branch, never hoisted past the dispatch.
        assert_eq!(branches[0].guard, Expr::binop(var("c"), ADD, var("d")));
    }
}
