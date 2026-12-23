//! Symbolic printer for CCL expressions.
//!
//! Renders a [`crate::ccl::Expr`] as a linear λ-calculus–style string using the
//! CCL symbolic syntax defined in the design docs:
//!
//! - `▷` for function application (`arg ▷ func`)
//! - `↦` for list index mappings (`[0 ↦ e0, 1 ↦ e1]`)
//! - `⇒` for function types (`A ⇒ B`)
//! - `λ … →` for lambda abstractions
//!
//! The public entry point is [`symbolic`].

use crate::ccl::module_type::AliasType;
use crate::ccl::place::Place;
use crate::ccl::ty::RenderCtx;
use crate::ccl::{
    ArithmeticKind, BinOpKind, BindingTransparency, Branch, Builtin, Expr, Lit, LogicKind, Type,
    TypedExprNode, UnaryOpKind, ccl_utils::is_trivially_true_predicate, source_projection_label,
};

// ---------------------------------------------------------------------------
// Precedence
// ---------------------------------------------------------------------------

/// Binding tightness levels for the symbolic printer.
///
/// Variants are ordered from loosest (`Lowest`) to tightest (`Atom`).
/// [`fmt`] uses this to decide when to insert parentheses: a subexpression
/// whose level is below the required minimum gets wrapped in `( )`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Precedence {
    /// `let`, `λ`, `case`, `join` — loosest binding.
    Lowest,
    /// `or` — all boolean-or operators share this level.
    Or,
    /// `and` — all boolean-and operators share this level.
    And,
    /// Prefix `not` — tighter than `and`/`or` so `not a and b` reads as `(not a) and b`.
    Not,
    /// `<`, `<=`, `>`, `>=`, `==`, `!=` — all comparisons share one level;
    /// chaining them (e.g. `a < b < c`) is not valid CCL, so no associativity
    /// issue arises between them.
    Cmp,
    /// `≫` — point-free function composition.
    ///
    /// Looser than arithmetic (`+`, `*`) so that `f ≫ g + 1` reads as
    /// `f ≫ (g + 1)`, matching the convention that composition is the
    /// outermost structure in a point-free expression.
    Compose,
    /// `+`, `-`, `++` — additive arithmetic and string concatenation share this
    /// level because they have equal precedence in Python and are all
    /// left-associative.
    Add,
    /// `*`, `//` — multiplicative operators share this level; they bind tighter
    /// than additive operators, matching standard arithmetic convention.
    Mul,
    /// `**` — exponentiation, tighter than the multiplicative operators (see
    /// [`binop_binding`] for the side it groups towards and its straddle of the unary
    /// minus).
    Pow,
    /// `▷` chains — tighter than all binary operators so `x + y ▷ f` requires
    /// explicit parens: `(x + y) ▷ f`.
    Apply,
    /// Prefix `-` — tightest binary-expression level; `-a * b` means `(-a) * b`.
    Unary,
    /// Subscripts and indexed access.
    Subscript,
    /// Variables and literals — never parenthesised.
    Atom,
}

impl Precedence {
    /// Returns the next tighter precedence level, or `Atom` if already at the top.
    ///
    /// Used for the right-hand operand of left-associative binary operators:
    /// `fmt(right, op_prec.next_highest())` forces parens when the right child
    /// has the same level as the operator (e.g. `a - (b - c)`).
    fn next_highest(self) -> Self {
        match self {
            Self::Lowest => Self::Or,
            Self::Or => Self::And,
            Self::And => Self::Not,
            Self::Not => Self::Cmp,
            Self::Cmp => Self::Compose,
            Self::Compose => Self::Add,
            Self::Add => Self::Mul,
            Self::Mul => Self::Pow,
            Self::Pow => Self::Apply,
            Self::Apply => Self::Unary,
            Self::Unary => Self::Subscript,
            Self::Subscript => Self::Atom,
            Self::Atom => Self::Atom,
        }
    }
}

// ---------------------------------------------------------------------------
// Public API
// ---------------------------------------------------------------------------

/// The Pi binders a rendering is inside of, innermost first — what gives a
/// [`Name::PiBound`](crate::ccl::Name::PiBound) reference a name to print.
///
/// A stored type spells a reference to one of its own functions as a de Bruijn
/// index, and the function that binds it carries the source spelling in its
/// name slot. Rendering descends through that function, so it holds the
/// spelling by the time it reaches the reference: a type reads with the same
/// names it read with before indices existed.
///
/// A borrowed cons list, so descending costs no allocation and no clone. An
/// unnamed function is an entry with no name: it counts as a crossing, because
/// the index counts crossings.
pub(crate) struct PiBinderEnv<'a> {
    binder: Crossed<'a>,
    outer: Option<&'a PiBinderEnv<'a>>,
}

/// What one crossing binds: one name (or none), or the components of a function's input.
#[derive(Clone, Copy)]
enum Crossed<'a> {
    One(Option<&'a crate::ccl::Name>),
    Components(&'a [Option<crate::ccl::Name>]),
}

impl<'a> PiBinderEnv<'a> {
    /// This environment with `binder`'s crossing crossed — the innermost entry of
    /// the result.
    pub(crate) fn crossing(
        outer: Option<&'a PiBinderEnv<'a>>,
        binder: Option<&'a crate::ccl::Name>,
    ) -> Self {
        PiBinderEnv {
            binder: Crossed::One(binder),
            outer,
        }
    }

    /// This environment with a function's codomain crossed, under its binder.
    pub(crate) fn crossing_fun(
        outer: Option<&'a PiBinderEnv<'a>>,
        binder: &'a crate::ccl::FunBinder,
    ) -> Self {
        let binder = match binder {
            crate::ccl::FunBinder::None => Crossed::One(None),
            crate::ccl::FunBinder::Whole(n) => Crossed::One(Some(n)),
            crate::ccl::FunBinder::Parameters(names) => Crossed::Components(names),
        };
        PiBinderEnv { binder, outer }
    }

    /// The spelling of the binder `index` crossings out (of its component `component`, if
    /// one), if the environment reaches that far and that crossing names it: a component of
    /// a whole binder `p` reads `p.j`. `None` leaves the reference to render as its
    /// display: the type is being shown detached from the function that binds it, and no
    /// spelling is available.
    fn lookup(env: Option<&Self>, index: u32, component: Option<u32>) -> Option<String> {
        let mut cur = env?;
        for _ in 0..index {
            cur = cur.outer?;
        }
        match (cur.binder, component) {
            (Crossed::One(name), None) => name.map(ToString::to_string),
            (Crossed::One(name), Some(j)) => name.map(|n| format!("{n}.{j}")),
            (Crossed::Components(names), Some(j)) => {
                names.get(j as usize)?.as_ref().map(ToString::to_string)
            }
            (Crossed::Components(_), None) => None,
        }
    }
}

/// Options for configuring the output of `symbolic`, and what it reads variables through.
struct SymbolicOpts<'a, 'r> {
    ctx: &'a RenderCtx<'r>,
    show_types: bool,
    /// The Pi binders the enclosing type rendering is inside of. Set only when
    /// [`Display for Type`](crate::ccl::Type) reaches a refinement predicate
    /// through one or more functions; empty at every other entry point, where a
    /// predicate is being shown on its own.
    pi_binders: Option<&'a PiBinderEnv<'a>>,
}

impl<'a, 'r> SymbolicOpts<'a, 'r> {
    fn new(ctx: &'a RenderCtx<'r>) -> Self {
        SymbolicOpts {
            ctx,
            show_types: false,
            pi_binders: None,
        }
    }
}

/// Render a CCL expression as a symbolic string, outside every run: a variable reads as
/// minted ([`RenderCtx::detached`]).
pub fn symbolic(expr: &Expr) -> String {
    symbolic_in(&RenderCtx::detached(), expr)
}

/// [`symbolic`], reading variables through `ctx`.
pub fn symbolic_in(ctx: &RenderCtx<'_>, expr: &Expr) -> String {
    fmt(expr, Precedence::Lowest, &SymbolicOpts::new(ctx))
}

/// Render a CCL expression as a symbolic string, with each node's type.
pub fn symbolic_typed(expr: &Expr) -> String {
    symbolic_typed_in(&RenderCtx::detached(), expr)
}

/// [`symbolic_typed`], reading variables through `ctx`.
pub fn symbolic_typed_in(ctx: &RenderCtx<'_>, expr: &Expr) -> String {
    fmt(
        expr,
        Precedence::Lowest,
        &SymbolicOpts {
            show_types: true,
            ..SymbolicOpts::new(ctx)
        },
    )
}

/// [`symbolic`] for a refinement predicate reached through `binders` functions,
/// so a reference to one of them prints as that function's binder name rather than as
/// its index. Called by `Display for Type`, with the context it renders in.
pub(crate) fn symbolic_under(
    expr: &Expr,
    binders: Option<&PiBinderEnv<'_>>,
    ctx: &RenderCtx<'_>,
) -> String {
    fmt(
        expr,
        Precedence::Lowest,
        &SymbolicOpts {
            pi_binders: binders,
            ..SymbolicOpts::new(ctx)
        },
    )
}

// ---------------------------------------------------------------------------
// Core recursive renderer
// ---------------------------------------------------------------------------

/// A type slot inside a term, rendered in the term's binder environment. The
/// slot may itself carry a reference to a function the enclosing type rendering
/// descended through, so it takes the same environment the predicate does.
fn ty_at<'a, 'r>(
    ty: &'a Type,
    opts: &'a SymbolicOpts<'a, 'r>,
) -> crate::ccl::ty::TypeUnder<'a, 'a, 'r> {
    crate::ccl::ty::TypeUnder(ty, opts.pi_binders, opts.ctx)
}

/// What a type alias names, rendered as [`ty_at`] renders a type, a Module
/// type entry by entry.
fn alias_type_at(ty: &AliasType, opts: &SymbolicOpts) -> String {
    match ty {
        AliasType::Type(ty) => ty_at(ty, opts).to_string(),
        AliasType::Module(module) => {
            let entries: Vec<String> = module
                .entries
                .iter()
                .map(|entry| format!("{}: {}", entry.name, alias_type_at(&entry.ty, opts)))
                .collect();
            format!("Module{{{}}}", entries.join(", "))
        }
    }
}

/// Render one transaction writer: `[reads]⇒[writes] over <source> do <body>` —
/// its read-set / write-set footprint and the per-position decision body.
fn fmt_transact_writer(w: &crate::ccl::WriterSite, opts: &SymbolicOpts) -> String {
    let names = |ks: &[crate::ccl::Name]| {
        ks.iter()
            .map(|n| n.base().to_string())
            .collect::<Vec<_>>()
            .join(", ")
    };
    format!(
        "[{}]⇒[{}] over {} do {}",
        names(&w.read_keys),
        names(&w.write_keys),
        fmt(&w.source, Precedence::Lowest, opts),
        fmt(&w.body, Precedence::Lowest, opts)
    )
}

/// A statement's rendering up to its continuation, and the continuation, which the full
/// rendering puts after `in` on the next line. `None` for a node that is not a statement.
fn statement_head<'e>(expr: &'e Expr, opts: &SymbolicOpts) -> Option<(String, &'e Expr)> {
    let binder_ty = |ty: &Type| {
        if matches!(ty, Type::Hole | Type::Infer(_) | Type::Undetermined(_)) {
            String::new()
        } else {
            format!(" : {}", ty_at(ty, opts))
        }
    };
    let (head, body): (String, &Expr) = match &expr.node {
        // `x := init` — the mutable variable introduction, rendered with the operator
        // that produced it so it is distinguishable from a `let` at a glance.
        TypedExprNode::MutDecl {
            storage,
            binding,
            init,
            body,
        } => {
            let annotation = if *storage == crate::ccl::StorageKind::Cell {
                let content = binding.ty.mut_value_type().unwrap_or(&Type::Hole);
                format!(" : Cell({})", ty_at(content, opts))
            } else {
                binder_ty(&binding.ty)
            };
            (
                format!(
                    "{}{} := {}",
                    binding.name,
                    annotation,
                    fmt(init, Precedence::Lowest, opts)
                ),
                body,
            )
        }
        TypedExprNode::Run {
            name, module, body, ..
        } => (format!("run {name} = {module}"), body),
        TypedExprNode::LetType { name, ty, body } => (
            format!("let type {name} = {}", alias_type_at(ty, opts)),
            body,
        ),
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => {
            // An opaque binder keeps CHL's `^=`. The two forms differ in what a
            // type lifted past the binder reads in its place, and nothing in the
            // term shows that, so one spelling would render them alike.
            let op = match binding.transparency {
                BindingTransparency::Transparent => "=",
                BindingTransparency::Opaque => "^=",
            };
            (
                format!(
                    "let {}{} {op} {}",
                    binding.name,
                    binder_ty(&binding.ty),
                    fmt(bound_expr, Precedence::Lowest, opts)
                ),
                body,
            )
        }
        // Mutually recursive group: `letrec b₁ = e₁; …; bₙ = eₙ`, bindings separated
        // by `; `. An `impl` or `instance` block's group renders the same way under `defs`.
        TypedExprNode::LetRec { bindings, body } | TypedExprNode::DefGroup { bindings, body } => {
            let keyword = if matches!(expr.node, TypedExprNode::LetRec { .. }) {
                "letrec"
            } else {
                "defs"
            };
            let binding_strs: Vec<_> = bindings
                .iter()
                .map(|(b, def)| {
                    format!(
                        "{}{} = {}",
                        b.name,
                        binder_ty(&b.ty),
                        fmt(def, Precedence::Lowest, opts)
                    )
                })
                .collect();
            (format!("{keyword} {}", binding_strs.join("; ")), body)
        }
        _ => return None,
    };
    Some((head, body))
}

/// Render `expr`, wrapping in `( )` if its precedence is below `min_prec`.
fn fmt(expr: &Expr, min_prec: Precedence, opts: &SymbolicOpts) -> String {
    crate::util::ensure_sufficient_stack(|| {
        let (self_prec, text) = fmt_inner(expr, opts);
        if self_prec < min_prec {
            format!("({text})")
        } else {
            text
        }
    })
}

/// The root followed by each projection, `.field` or `[index]`.
fn fmt_place(place: &Place, opts: &SymbolicOpts) -> String {
    use crate::ccl::place::Projection;
    let mut target = place.root.to_string();
    for step in &place.path {
        match step {
            Projection::Field { key, .. } => target.push_str(&format!(".{key}")),
            Projection::Index(key) => {
                target.push_str(&format!("[{}]", fmt(key, Precedence::Lowest, opts)))
            }
        }
    }
    target
}

/// Returns `(self_prec, rendered_text)` without outer parentheses.
fn fmt_inner(expr: &Expr, opts: &SymbolicOpts) -> (Precedence, String) {
    let res = match &expr.node {
        TypedExprNode::Borrow(place) => (Precedence::Unary, format!("&{}", fmt_place(place, opts))),
        // Surface form: the element, then each generator followed by its
        // guards, which is CHL's own spelling. The comprehension phase turns
        // this into the `cast`/`λ`/`▷` encoding, so a tree that still carries
        // one renders as the comprehension it is.
        TypedExprNode::Comprehension {
            generators,
            element,
        } => {
            let mut out = format!("[{}", fmt(element, Precedence::Lowest, opts));
            for g in generators {
                out.push_str(&format!(
                    " for {} in {}",
                    g.target.name,
                    fmt(&g.iter, Precedence::Lowest, opts)
                ));
                for guard in &g.guards {
                    out.push_str(&format!(" if {}", fmt(guard, Precedence::Lowest, opts)));
                }
            }
            out.push(']');
            (Precedence::Atom, out)
        }
        TypedExprNode::Lit(lit) => (Precedence::Atom, fmt_lit(lit)),

        // A `PiBound` reference prints as the name of the function that binds
        // it when the rendering descended through that function (see
        // [`PiBinderEnv`]), and as the bare index when it did not.
        TypedExprNode::Var(name) => {
            let spelling = match name.pi_bound_index() {
                Some(k) => PiBinderEnv::lookup(opts.pi_binders, k, name.pi_bound_component())
                    .unwrap_or_else(|| name.to_string()),
                None => name.to_string(),
            };
            (Precedence::Atom, spelling)
        }

        TypedExprNode::LoadFrom(name) => (Precedence::Atom, format!("load_from({name})")),
        TypedExprNode::Reading(reading) => (Precedence::Atom, format!("{}()", reading.kind)),

        TypedExprNode::Builtin(Builtin::VariantProject(tag)) => {
            (Precedence::Atom, format!("variant_project(`{tag})"))
        }

        TypedExprNode::Builtin(Builtin::VariantWrap(tag)) => {
            (Precedence::Atom, format!("variant_wrap(`{tag})"))
        }

        // The binary flattening keeps the bare name; a wider one names its arity.
        TypedExprNode::Builtin(Builtin::Uncurry(n)) if *n != 2 => {
            (Precedence::Atom, format!("uncurry({n})"))
        }

        TypedExprNode::Builtin(Builtin::CtorIs(c)) => (
            Precedence::Atom,
            format!("ctor_is({}::{})", c.decl.name, c.ctor),
        ),

        TypedExprNode::Builtin(Builtin::CtorPayload(c)) => (
            Precedence::Atom,
            format!("ctor_payload({}::{})", c.decl.name, c.ctor),
        ),

        TypedExprNode::Builtin(Builtin::VariantIs(tag)) => {
            (Precedence::Atom, format!("variant_is(`{tag})"))
        }

        TypedExprNode::Builtin(Builtin::Reading(reading)) => {
            (Precedence::Atom, format!("reading({})", reading.kind))
        }

        TypedExprNode::Builtin(Builtin::Primitive(p)) => (Precedence::Atom, p.spelling()),

        TypedExprNode::Builtin(b) => (Precedence::Atom, b.name().to_string()),
        TypedExprNode::TraitFn {
            trait_, function, ..
        } => (Precedence::Atom, format!("{trait_}::{function}")),

        TypedExprNode::BinOp {
            left, op, right, ..
        } => {
            let Binding {
                own,
                left: l,
                right: r,
            } = binop_binding(op);
            let sym = op.sym();
            let l = fmt(left, l, opts);
            let r = fmt(right, r, opts);
            (own, format!("{l} {sym} {r}"))
        }

        TypedExprNode::UnaryOp(op, operand, _) => match op {
            UnaryOpKind::Neg => {
                let s = format!("-{}", fmt(operand, Precedence::Unary, opts));
                (Precedence::Unary, s)
            }
            UnaryOpKind::Not => {
                let s = format!("not {}", fmt(operand, Precedence::Not, opts));
                (Precedence::Not, s)
            }
            UnaryOpKind::NotRefined => {
                let s = format!("^not {}", fmt(operand, Precedence::Not, opts));
                (Precedence::Not, s)
            }
        },

        TypedExprNode::Apply { function, argument } => {
            // Apply is left-associative: `x ▷ f ▷ g` means `(x ▷ f) ▷ g`.
            // Render arg at Apply so a nested Apply is not parenthesised
            // (left-assoc), but Lambda / BinOp / etc. are.
            // Iterate at an unrefined site is rendered as the bare `iterate`
            // atom (without the boilerplate trivially-true predicate) — the
            // predicate is implicit at unrefined sites, and showing
            // `true ▷ const ▷ iterate` at every program root drowns the
            // useful structure in marker noise.  The full `pred ▷ iterate`
            // form still renders normally when the predicate is non-trivial.
            if matches!(function.node, TypedExprNode::Builtin(Builtin::Iterate))
                && is_trivially_true_predicate(argument)
            {
                return (Precedence::Atom, "iterate".to_string());
            }
            let is_proj = matches!(function.node, TypedExprNode::Proj(..));
            let rendered_arg = fmt(argument, Precedence::Apply, opts);
            let rendered_func = fmt_apply_func(function, opts);
            let rendered_ap = if is_proj {
                // Postfix dot-access: `t ▷ .0` renders as `t.0` (no space or ▷).
                format!("{rendered_arg}{rendered_func}")
            } else {
                format!("{rendered_arg} ▷ {rendered_func}")
            };
            (Precedence::Apply, rendered_ap)
        }

        // Cast renders as `cast(value)` post-inference, or
        // `cast(target, value)` pre-inference.  After inference the refined
        // target type lives on `expr.ty` and is surfaced separately by callers
        // (`symbolic_typed` and the test harness append a `:type` suffix to
        // the outer expression), so inlining `target` here just duplicates
        // information and bloats nested-cast dumps quadratically.  Before
        // inference, `expr.ty` is still a `Hole`/`Infer` placeholder and
        // `target` is the only place the type is visible, so render it inline.
        TypedExprNode::Cast { value, target } => {
            let rendered_arg = fmt(value, Precedence::Lowest, opts);
            let text = match &expr.ty {
                Type::Hole | Type::Infer(_) | Type::Undetermined(_) => {
                    format!("cast({}, {rendered_arg})", ty_at(target, opts))
                }
                _ => format!("cast({rendered_arg})"),
            };
            (Precedence::Atom, text)
        }

        TypedExprNode::Member { key, domain, .. } => (
            Precedence::Atom,
            format!(
                "({}: {})",
                fmt(key, Precedence::Lowest, opts),
                ty_at(domain, opts)
            ),
        ),
        TypedExprNode::Lambda { params, body } => {
            // Domain refinements ride the type lattice, so they render as part
            // of each param's `ty` (a `Type::Refinement`) via `Display for Type`.
            let param = |p: &crate::ccl::TypedBinding| match &p.ty {
                Type::Hole | Type::Infer(_) | Type::Undetermined(_) => p.name.to_string(),
                ty => format!("{} : {}", p.name, ty_at(ty, opts)),
            };
            let header = match params.as_slice() {
                [one] => format!("λ {}", param(one)),
                many => format!(
                    "λ ({})",
                    many.iter().map(param).collect::<Vec<_>>().join(", ")
                ),
            };
            let body_str = fmt(body, Precedence::Lowest, opts);
            (Precedence::Lowest, format!("{header} → {body_str}"))
        }

        TypedExprNode::Aggregate { input, kind } => {
            let input_str = fmt(input, Precedence::Lowest, opts);
            (Precedence::Lowest, format!("{kind:?}({input_str})"))
        }

        TypedExprNode::MutDecl { .. }
        | TypedExprNode::Run { .. }
        | TypedExprNode::LetType { .. }
        | TypedExprNode::Let { .. }
        | TypedExprNode::LetRec { .. }
        | TypedExprNode::DefGroup { .. } => {
            let Some((head, body)) = statement_head(expr, opts) else {
                unreachable!("`statement_head` renders every statement node")
            };
            let body_str = fmt(body, Precedence::Lowest, opts);
            (Precedence::Lowest, format!("{head}\nin {body_str}"))
        }

        TypedExprNode::List(elts) => {
            let items: Vec<_> = elts
                .iter()
                .map(|e| fmt(e, Precedence::Lowest, opts))
                .collect();
            (Precedence::Atom, format!("[{}]", items.join(", ")))
        }

        TypedExprNode::Tuple(elts) => {
            let items: Vec<_> = elts
                .iter()
                .map(|e| fmt(e, Precedence::Lowest, opts))
                .collect();
            (Precedence::Atom, format!("({})", items.join(", ")))
        }

        TypedExprNode::Arguments(elts) => {
            let items: Vec<_> = elts
                .iter()
                .map(|e| fmt(e, Precedence::Lowest, opts))
                .collect();
            (Precedence::Atom, format!("args({})", items.join(", ")))
        }

        TypedExprNode::Record(fields) => {
            let items: Vec<_> = fields
                .iter()
                .map(|entry| {
                    let k = &entry.label;
                    format!("{k}: {}", fmt(&entry.value, Precedence::Lowest, opts))
                })
                .collect();
            (Precedence::Atom, format!("({})", items.join(", ")))
        }

        TypedExprNode::Case {
            scrutinee,
            branches,
            ..
        } => {
            let arms: Vec<_> = branches
                .iter()
                .map(
                    |Branch {
                         pattern,
                         guard,
                         body,
                     }| {
                        // A literal-`true` guard on a pattern branch is the
                        // "no secondary filter" sentinel; suppress it so a bare
                        // ``case `Tag(x):`` doesn't render a spurious `if true`.
                        let is_true_guard =
                            matches!(&guard.node, TypedExprNode::Lit(Lit::Bool(true)));
                        match pattern {
                            Some(p) => {
                                let guard_str = if is_true_guard {
                                    String::new()
                                } else {
                                    format!(" if {}", fmt(guard, Precedence::Lowest, opts))
                                };
                                // Destructuring mirrors construction: `` `tag(binder) ``,
                                // or `N::c(binder)` for a nominal constructor.
                                format!(
                                    "{}({}){} → {}",
                                    p.head,
                                    p.binding.name,
                                    guard_str,
                                    fmt(body, Precedence::Lowest, opts)
                                )
                            }
                            None => format!(
                                "{} → {}",
                                fmt(guard, Precedence::Lowest, opts),
                                fmt(body, Precedence::Lowest, opts)
                            ),
                        }
                    },
                )
                .collect();
            match scrutinee {
                Some(s) => (
                    Precedence::Lowest,
                    format!(
                        "match {} {{ {} }}",
                        fmt(s, Precedence::Lowest, opts),
                        arms.join("; ")
                    ),
                ),
                None => (Precedence::Lowest, format!("{{ {} }}", arms.join("; "))),
            }
        }

        TypedExprNode::Raise { value } => (
            Precedence::Lowest,
            format!("raise {}", fmt(value, Precedence::Lowest, opts)),
        ),
        // `try { body } except T as e → handler; …`, each clause in source order.
        TypedExprNode::Try { body, handlers } => {
            let clauses: Vec<String> = handlers
                .iter()
                .map(|h| {
                    format!(
                        "except {} as {} → {}",
                        h.catches,
                        h.binding.name,
                        fmt(&h.body, Precedence::Lowest, opts)
                    )
                })
                .collect();
            (
                Precedence::Lowest,
                format!(
                    "try {{ {} }} {}",
                    fmt(body, Precedence::Lowest, opts),
                    clauses.join("; ")
                ),
            )
        }

        // `method(m; Shape::m, Box::m)`: the name, then each candidate.
        TypedExprNode::Method {
            name, candidates, ..
        } => {
            let cs: Vec<String> = candidates
                .iter()
                .map(|c| fmt(&c.function, Precedence::Lowest, opts))
                .collect();
            (
                Precedence::Atom,
                format!("method({name}; {})", cs.join(", ")),
            )
        }
        // Construction is CHL's `` `tag(payload) ``. The payload is always
        // rendered, including the nullary constructor's `unit`: this is a term,
        // and the `Unit`-valued expression sitting there is a real node — unlike
        // an arm's *type*, where "stores nothing" is the whole content and the
        // surface spells it `` `tag ``.
        TypedExprNode::VariantCtor {
            tag_occurrence: _,
            tag,
            payload,
        } => (
            Precedence::Atom,
            format!("`{tag}({})", fmt(payload, Precedence::Lowest, opts)),
        ),
        // A nominal constructor keeps its type's name, as the source spells it.
        TypedExprNode::NominalCtor {
            decl,
            ctor,
            payload,
        } => (
            Precedence::Atom,
            format!(
                "{}::{ctor}({})",
                decl.name,
                fmt(payload, Precedence::Lowest, opts)
            ),
        ),

        // `transact (k = init, …) { [reads]⇒[writes] over <source> do <body>;
        // … }` — the shared keys with their seeds, then one writer clause per
        // concurrent writer. Reads of a key are the record projection
        // `__hist.k` elsewhere in the tree, not shown here.
        //
        // A **nested** `Transact` renders `transact under 𝑃 (…) { … }`, where `𝑃` is the
        // writers' parameter: every component is a morphism of it rather than a closed
        // value, so the seeds and the source read differently from a top-level
        // `Transact`'s. Two `Transact`s that differ only in that are different nodes —
        // `content_hash` hashes the slot — so rendering them alike is what makes a
        // nested one unreadable beside a flat one.
        TypedExprNode::Transact {
            keys,
            writers,
            parameter,
            fed_back,
            ..
        } => {
            let under = match parameter {
                Some(p) => format!("under {} ", ty_at(p, opts)),
                None => String::new(),
            };
            let key_strs: Vec<_> = keys
                .iter()
                .map(|k| format!("{} = {}", k.name, fmt(&k.init, Precedence::Lowest, opts)))
                .collect();
            // The values the store computes from its own commits: a tap as the field of the
            // store's record it is, a binding as its value, and its record field where the
            // continuation reads it too.
            let fed = if fed_back.is_empty() {
                String::new()
            } else {
                let entries: Vec<_> = fed_back
                    .iter()
                    .map(|fed| match &fed.value {
                        crate::ccl::FedValue::Tap(field) => {
                            format!("{} = .{field}", fed.binding.name)
                        }
                        crate::ccl::FedValue::Let { value, field } => {
                            let value = fmt(value, Precedence::Lowest, opts);
                            match field {
                                Some(field) => {
                                    format!("{} = {value} as .{field}", fed.binding.name)
                                }
                                None => format!("{} = {value}", fed.binding.name),
                            }
                        }
                    })
                    .collect();
                format!("fed ({}) ", entries.join("; "))
            };
            let writer_strs: Vec<_> = writers
                .iter()
                .map(|w| fmt_transact_writer(w, opts))
                .collect();
            (
                Precedence::Lowest,
                format!(
                    "transact {under}({}) {fed}{{ {} }}",
                    key_strs.join(", "),
                    writer_strs.join("; ")
                ),
            )
        }

        // Direct-mirror statement loop: `for i in xs do body`. The position is the compiler's.
        TypedExprNode::For {
            target, iter, body, ..
        } => (
            Precedence::Lowest,
            format!(
                "for {} in {} do {}",
                target.name,
                fmt(iter, Precedence::Apply, opts),
                fmt(body, Precedence::Lowest, opts)
            ),
        ),

        // Mutable-variable write: `x := e` — distinct from let-binding `=`
        // (the name references its introduction; it is not a fresh binder).
        TypedExprNode::MutWrite { place, value } => {
            let target = fmt_place(place, opts);
            (
                Precedence::Lowest,
                format!("{target} := {}", fmt(value, Precedence::Lowest, opts)),
            )
        }

        TypedExprNode::Source(name, keys) if keys.is_empty() => {
            (Precedence::Atom, format!("source({name})"))
        }
        TypedExprNode::Source(name, keys) => (
            Precedence::Atom,
            format!("source({name}, {})", source_projection_label(keys)),
        ),

        TypedExprNode::Compose(elts) => fmt_nary(elts, Precedence::Compose, "≫", "Compose", opts),

        // A realized conditional renders as the join of its legs under `realized`, so it reads
        // apart from a fan-out's `⊔`.
        TypedExprNode::Realized { legs, .. } => (
            Precedence::Atom,
            format!(
                "realized({})",
                legs.iter()
                    .map(|l| fmt(l, Precedence::Lowest, opts))
                    .collect::<Vec<_>>()
                    .join("; ")
            ),
        ),

        // `⊔` is the join in the partial-function order: the operands are partial maps over one
        // domain, merged where their domains are disjoint. `Copair` copairs operands over
        // distinct domains into their coproduct and renders `⊎`.
        TypedExprNode::DisjointJoin(operands) => {
            fmt_nary(operands, Precedence::And, "⊔", "DisjointJoin", opts)
        }

        // `Copair` renders `⊎` rather than its CHL spelling `++`, because this form already renders
        // `Concat` as `++` (`BinOpKind::sym`). `And` precedence makes arithmetic and comparisons
        // bind tighter.
        TypedExprNode::Copair(operands) => fmt_nary(operands, Precedence::And, "⊎", "Copair", opts),

        TypedExprNode::Proj(key) => (Precedence::Atom, format!(".{key}")),

        TypedExprNode::ExprStmt { expr, body } => {
            let expr_str = fmt(expr, Precedence::Lowest, opts);
            let body_str = fmt(body, Precedence::Lowest, opts);
            (Precedence::Lowest, format!("{expr_str}; {body_str}"))
        }

        TypedExprNode::Feed {
            name_occurrence: _,
            name,
            value,
            row: _,
            site: _,
        } => {
            let val_str = fmt(value, Precedence::Lowest, opts);
            (Precedence::Atom, format!("feed({name}, {val_str})"))
        }

        TypedExprNode::Define {
            name_occurrence: _,
            name,
            value,
        } => {
            let val_str = fmt(value, Precedence::Lowest, opts);
            (Precedence::Atom, format!("define({name}, {val_str})"))
        }

        TypedExprNode::Defer => (Precedence::Atom, "defer".to_string()),
        TypedExprNode::Abstract => (Precedence::Atom, "abstract".to_string()),

        TypedExprNode::Begin {
            domain,
            body,
            commits_on,
        } => {
            let body_str = fmt(body, Precedence::Lowest, opts);
            let realm = match domain.transaction_realm() {
                Some(realm) if !realm.is_default_realm() => format!("({})", ty_at(realm, opts)),
                _ => String::new(),
            };
            let on = match commits_on {
                Some(tag) => format!(" on `{tag}"),
                None => String::new(),
            };
            (
                Precedence::Atom,
                format!("begin{realm}{on} {{ {body_str} }}"),
            )
        }

        TypedExprNode::Error => (Precedence::Atom, "<error>".to_string()),
    };
    if opts.show_types {
        (res.0, format!("{}:<{}>", res.1, ty_at(&expr.ty, opts)))
    } else {
        res
    }
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

/// Render an n-ary left-associative node as `e₀ sym e₁ sym … sym eₙ₋₁` at `prec`. The first
/// operand renders at `prec` and each later one a level tighter, so a nested operand at the same
/// precedence is parenthesized in every position but the first.
fn fmt_nary(
    operands: &[Expr],
    prec: Precedence,
    sym: &str,
    node: &str,
    opts: &SymbolicOpts,
) -> (Precedence, String) {
    let mut it = operands.iter();
    let first = fmt(
        it.next().unwrap_or_else(|| panic!("{node} is non-empty")),
        prec,
        opts,
    );
    let rest = it
        .map(|e| fmt(e, prec.next_highest(), opts))
        .collect::<Vec<_>>()
        .join(&format!(" {sym} "));
    (prec, format!("{first} {sym} {rest}"))
}

/// Render `func` in the function position of an application.
///
/// The RHS of an `Apply` must bind tighter than `▷` itself, otherwise the
/// rendered string re-parses to a different AST. Concretely, anything whose
/// rendered precedence is at or below [`Precedence::Apply`] needs parens:
///
/// - [`TypedExprNode::Apply`] in func position: same-prec on the right side
///   of a left-associative `▷` would re-associate to the left, so wrap
///   (`y ▷ (x ▷ f)` vs. the wrong `y ▷ x ▷ f` ≡ `(y ▷ x) ▷ f`).
/// - Lower-precedence nodes (`Lambda`, `Compose`, `BinOp`, `Let`, `Case`, …):
///   their top-level operator is looser than `▷`, so without parens the
///   string parses with the wrong grouping.
/// - Atomic nodes (`Var`, `Lit`, `Tuple`, `Record`, `List`, `Proj`, …):
///   no wrapping needed.
///
/// The `Proj` case is kept specially by the caller ([`fmt_inner`] for
/// `TypedExprNode::Apply`) so that `t ▷ .0` renders as postfix `t.0`; this
/// function still renders a bare `Proj` unwrapped (it is [`Precedence::Atom`]),
/// which is what that path needs.
///
/// Implementation: render at `Precedence::Apply.next_highest()` so that
/// [`fmt`]'s built-in precedence handling inserts parens for every node at
/// or below [`Precedence::Apply`] — including a nested `Apply` (same prec
/// as outer `▷`), which would otherwise silently re-associate.
fn fmt_apply_func(func: &Expr, opts: &SymbolicOpts) -> String {
    fmt(func, Precedence::Apply.next_highest(), opts)
}

/// Render a [`Lit`] as its CCL symbolic form.
fn fmt_lit(lit: &Lit) -> String {
    match lit {
        Lit::Int(n) => n.to_string(),
        Lit::String(s) => format!("\"{}\"", s.escape_default()),
        Lit::Bool(b) => b.to_string(),
        Lit::Unit => "unit".to_string(),
    }
}

/// The level a binary operator renders at, and the threshold each operand renders under.
///
/// One pair per operator rather than a level plus an associativity rule. The side an
/// operator groups towards is the side whose threshold equals its own level, so
/// associativity is a *shape* of the pair; and `**`'s straddle of the unary minus is the
/// same pair stating two different levels, which one number and an associativity cannot
/// say between them.
struct Binding {
    /// What the rendering binds at, for the enclosing position to decide against.
    own: Precedence,
    /// The threshold the left operand renders under.
    left: Precedence,
    /// The threshold the right operand renders under.
    right: Precedence,
}

/// Return the binding powers of a binary operator.
fn binop_binding(op: &BinOpKind) -> Binding {
    // Groups to the left: the left operand keeps a child of the same level bare, and the
    // right parenthesises one, so the rendering re-parses with the grouping it was built
    // from.
    let leftward = |own: Precedence| Binding {
        own,
        left: own,
        right: own.next_highest(),
    };
    match op.unrefined() {
        BinOpKind::BoolLogic(LogicKind::Or | LogicKind::Nor | LogicKind::Xor | LogicKind::Xnor) => {
            leftward(Precedence::Or)
        }
        BinOpKind::BoolLogic(LogicKind::And | LogicKind::Nand) => leftward(Precedence::And),
        BinOpKind::Compare(_) => leftward(Precedence::Cmp),
        BinOpKind::Arithmetic(ArithmeticKind::Add | ArithmeticKind::Sub) | BinOpKind::Concat => {
            leftward(Precedence::Add)
        }
        BinOpKind::Arithmetic(ArithmeticKind::Mul | ArithmeticKind::FloorDiv) => {
            leftward(Precedence::Mul)
        }
        BinOpKind::Arithmetic(ArithmeticKind::Pow) => Binding {
            own: Precedence::Pow,
            // **`**` straddles the unary minus**: tighter than the one on its left, looser
            // than the one on its right (`docs/chl-spec.md`, "2.3 Expression precedence").
            // At `Pow.next_highest()` a negated *base* renders bare and `-a ** b` reads
            // back as `-(a ** b)`, the other tree.
            left: Precedence::Unary.next_highest(),
            // Groups to the right, so the exponent keeps a `**` of its own bare, and a
            // minus there is already tighter than this level.
            right: Precedence::Pow,
        },
        refined => unreachable!("`unrefined` answers no `{refined:?}`"),
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::symbolic;
    use crate::ccl::BaseType;
    use crate::ccl::Occurrence;
    use crate::ccl::RecordEntry;
    use crate::ccl::infer::solver::Solver;
    use crate::ccl::{
        AggregateKind, ArithmeticKind, BinOpKind, BindingTransparency, Branch, Expr, Lit,
        LogicKind, Refinement, TransactKey, Type, TypedBinding, TypedExpr, TypedExprNode,
        UnaryOpKind, WriterSite,
    };
    use rstest::rstest;
    use std::rc::Rc;

    // -----------------------------------------------------------------------
    // Per-variant direct-construction tests
    // -----------------------------------------------------------------------

    #[rstest]
    // Literals
    #[case(Expr::lit(Lit::int(42)), "42")]
    #[case(Expr::lit(Lit::String("hi".into())), r#""hi""#)]
    #[case(Expr::lit(Lit::Bool(true)), "true")]
    #[case(Expr::lit(Lit::Unit), "unit")]
    // Variable
    #[case(Expr::var("x"), "x")]
    // Proj: bare tuple index and record field
    #[case(Expr::proj_index(0), ".0")]
    #[case(Expr::proj_index(1), ".1")]
    #[case(Expr::proj_field("name".to_string()), ".name")]
    // Apply with Proj as function: renders as postfix dot-access `t.0` / `r.id`
    #[case(Expr::apply(Expr::var("x"), Expr::proj_index(0)), "x.0")]
    #[case(
        Expr::apply(Expr::var("r"), Expr::proj_field("id".to_string())),
        "r.id"
    )]
    // BinOp: left-assoc, no parens on left child at same prec
    #[case(
        Expr::binop(
            Expr::binop(
                Expr::var("a"),
                BinOpKind::Arithmetic(ArithmeticKind::Add),
                Expr::var("b")
            ),
            BinOpKind::Arithmetic(ArithmeticKind::Add),
            Expr::var("c"),
        ),
        "a + b + c"
    )]
    // BinOp: right child at same prec needs parens (left-assoc)
    #[case(
        Expr::binop(
            Expr::var("a"),
            BinOpKind::Arithmetic(ArithmeticKind::Sub),
            Expr::binop(
                Expr::var("b"),
                BinOpKind::Arithmetic(ArithmeticKind::Sub),
                Expr::var("c")
            ),
        ),
        "a - (b - c)"
    )]
    // BinOp: lower-prec left child needs parens inside higher-prec op
    #[case(
        Expr::binop(
            Expr::binop(
                Expr::var("a"),
                BinOpKind::Arithmetic(ArithmeticKind::Add),
                Expr::var("b")
            ),
            BinOpKind::Arithmetic(ArithmeticKind::Mul),
            Expr::var("c"),
        ),
        "(a + b) * c"
    )]
    // BinOp: tighter right child never needs parens
    #[case(
        Expr::binop(
            Expr::var("a"),
            BinOpKind::Arithmetic(ArithmeticKind::Add),
            Expr::binop(
                Expr::var("b"),
                BinOpKind::Arithmetic(ArithmeticKind::Mul),
                Expr::var("c")
            ),
        ),
        "a + b * c"
    )]
    // BinOp: `**` groups to the right, so the nested exponent renders bare
    #[case(
        Expr::binop(
            Expr::var("a"),
            BinOpKind::Arithmetic(ArithmeticKind::Pow),
            Expr::binop(
                Expr::var("b"),
                BinOpKind::Arithmetic(ArithmeticKind::Pow),
                Expr::var("c")
            ),
        ),
        "a ** b ** c"
    )]
    // BinOp: and its nested *base* is the tree the bare form does not mean
    #[case(
        Expr::binop(
            Expr::binop(
                Expr::var("a"),
                BinOpKind::Arithmetic(ArithmeticKind::Pow),
                Expr::var("b")
            ),
            BinOpKind::Arithmetic(ArithmeticKind::Pow),
            Expr::var("c"),
        ),
        "(a ** b) ** c"
    )]
    // BinOp: a negated **base** parenthesises — `**` binds tighter than the minus on its
    // left, so the bare `-a ** b` reads back as `-(a ** b)`.
    #[case(
        Expr::binop(
            Expr::unary(UnaryOpKind::Neg, Expr::var("a")),
            BinOpKind::Arithmetic(ArithmeticKind::Pow),
            Expr::var("b"),
        ),
        "(-a) ** b"
    )]
    // BinOp: a negated **exponent** does not — the minus there is already tighter.
    #[case(
        Expr::binop(
            Expr::var("a"),
            BinOpKind::Arithmetic(ArithmeticKind::Pow),
            Expr::unary(UnaryOpKind::Neg, Expr::var("b")),
        ),
        "a ** -b"
    )]
    // BinOp: `**` binds tighter than `*` on either side
    #[case(
        Expr::binop(
            Expr::binop(
                Expr::var("a"),
                BinOpKind::Arithmetic(ArithmeticKind::Pow),
                Expr::var("b")
            ),
            BinOpKind::Arithmetic(ArithmeticKind::Mul),
            Expr::binop(
                Expr::var("c"),
                BinOpKind::Arithmetic(ArithmeticKind::Pow),
                Expr::var("d")
            ),
        ),
        "a ** b * c ** d"
    )]
    // UnaryOp(Neg) inside Mul: Unary > Mul, so -a needs no parens as left child
    #[case(
        Expr::binop(
            Expr::unary(UnaryOpKind::Neg, Expr::var("a")),
            BinOpKind::Arithmetic(ArithmeticKind::Mul),
            Expr::var("b"),
        ),
        "-a * b"
    )]
    // UnaryOp(Not): And sub-expr needs parens (Not > And)
    #[case(
        Expr::unary(
            UnaryOpKind::Not,
            Expr::binop(Expr::var("a"), BinOpKind::BoolLogic(LogicKind::And), Expr::var("b")),
        ),
        "not (a and b)"
    )]
    // UnaryOp(Not): Or sub-expr needs parens (Not > Or)
    #[case(
        Expr::unary(
            UnaryOpKind::Not,
            Expr::binop(Expr::var("a"), BinOpKind::BoolLogic(LogicKind::Or), Expr::var("b")),
        ),
        "not (a or b)"
    )]
    // Apply: basic pipe notation
    #[case(Expr::apply(Expr::var("x"), Expr::var("f")), "x ▷ f")]
    // Apply: inner Apply in arg position — left-assoc, no extra parens
    #[case(
        Expr::apply(Expr::apply(Expr::var("x"), Expr::var("f")), Expr::var("g"),),
        "x ▷ f ▷ g"
    )]
    // Apply: inner Apply in func position — gets parens to disambiguate
    #[case(
        Expr::apply(Expr::var("y"), Expr::apply(Expr::var("x"), Expr::var("f")),),
        "y ▷ (x ▷ f)"
    )]
    // Apply: Lambda in func position gets parens
    #[case(
        Expr::apply(
            Expr::var("v"),
            Expr::lambda("x", Occurrence::mint(), Type::infer(&mut Solver::new()), Expr::var("x")),
        ),
        "v ▷ (λ x → x)"
    )]
    // Apply: Compose in func position gets parens (Compose < Apply so the
    // naked chain `x ▷ f ≫ g` would re-parse as `(x ▷ f) ≫ g`).
    #[case(
        Expr::apply(
            Expr::var("x"),
            Expr::compose(vec![Expr::var("f"), Expr::var("g")]),
        ),
        "x ▷ (f ≫ g)"
    )]
    // N-ary nodes: a nested operand at the node's own precedence takes parens after the first.
    #[case(
        Expr::compose(vec![Expr::compose(vec![Expr::var("f"), Expr::var("g")]), Expr::var("h")]),
        "f ≫ g ≫ h"
    )]
    #[case(
        Expr::compose(vec![Expr::var("f"), Expr::compose(vec![Expr::var("g"), Expr::var("h")])]),
        "f ≫ (g ≫ h)"
    )]
    #[case(Expr::copair(vec![Expr::var("a"), Expr::var("b"), Expr::var("c")]), "a ⊎ b ⊎ c")]
    #[case(
        Expr::copair(vec![Expr::disjoint_join(vec![Expr::var("a"), Expr::var("b")]), Expr::var("c")]),
        "a ⊔ b ⊎ c"
    )]
    #[case(
        Expr::copair(vec![Expr::var("a"), Expr::disjoint_join(vec![Expr::var("b"), Expr::var("c")])]),
        "a ⊎ (b ⊔ c)"
    )]
    #[case(Expr::disjoint_join(vec![Expr::var("a"), Expr::var("b")]), "a ⊔ b")]
    #[case(
        Expr::disjoint_join(vec![
            Expr::disjoint_join(vec![Expr::var("a"), Expr::var("b")]),
            Expr::var("c"),
        ]),
        "a ⊔ b ⊔ c"
    )]
    #[case(
        Expr::disjoint_join(vec![Expr::var("a"), Expr::copair(vec![Expr::var("b"), Expr::var("c")])]),
        "a ⊔ (b ⊎ c)"
    )]
    #[case(
        Expr::copair(vec![
            Expr::binop(Expr::var("a"), BinOpKind::Arithmetic(ArithmeticKind::Add), Expr::var("b")),
            Expr::var("c"),
        ]),
        "a + b ⊎ c"
    )]
    // Apply: Compose-with-nested-Apply in func position — the motivating
    // bug case. The inner `(mul, 1 ▷ const) ▷ zip` must stay inside the
    // Compose, and the whole Compose must be parenthesised so the outer
    // `▷` does not re-associate across the `≫`.
    #[case(
        Expr::apply(
            Expr::tuple(vec![Expr::lit(Lit::int(3)), Expr::lit(Lit::int(4))]),
            Expr::compose(vec![
                Expr::apply(
                    Expr::tuple(vec![
                        Expr::var("mul"),
                        Expr::apply(Expr::lit(Lit::int(1)), Expr::var("const")),
                    ]),
                    Expr::var("zip"),
                ),
                Expr::var("add"),
            ]),
        ),
        "(3, 4) ▷ ((mul, 1 ▷ const) ▷ zip ≫ add)"
    )]
    // Apply: BinOp in func position gets parens (Add/Mul/Cmp/And/Or/Not
    // all sit below Apply, so `x ▷ f + g` without parens re-parses as
    // `(x ▷ f) + g`).
    #[case(
        Expr::apply(
            Expr::var("x"),
            Expr::binop(
                Expr::var("f"),
                BinOpKind::Arithmetic(ArithmeticKind::Add),
                Expr::var("g"),
            ),
        ),
        "x ▷ (f + g)"
    )]
    // Apply: Let in func position gets parens (Let is Lowest).
    #[case(
        Expr::apply(
            Expr::var("x"),
            Expr::let_bind("f", Occurrence::mint(), Expr::var("g"), Expr::var("f")),
        ),
        indoc::indoc! {r#"
            x ▷ (let f = g
            in f)"#}
    )]
    // Lambda (unannotated)
    #[case(
        Expr::lambda("x", Occurrence::mint(), Type::infer(&mut Solver::new()), Expr::var("x")),
        "λ x → x"
    )]
    // Lambda (annotated)
    #[case(
        Expr::lambda("x", Occurrence::mint(), Type::Base(BaseType::Int), Expr::var("x")),
        "λ x : Int → x"
    )]
    // Lambda with function type annotation
    #[case(
        Expr::lambda(
            "x",
            Occurrence::mint(),
            Type::Fun { binder: crate::ccl::FunBinder::None, fun_kind: crate::ccl::ty::FunKind::Compute, domain: Box::new(Type::Base(BaseType::Int)), codomain: Box::new(Type::Base(BaseType::Bool)) , capabilities: crate::ccl::capabilities::Capabilities::none() },
            Expr::var("x"),
        ),
        "λ x : (Int ⇒ Bool) → x"
    )]
    // Let (unannotated — bound_expr.ty is Unknown so no annotation printed)
    #[case(
        Expr::let_bind("x", Occurrence::mint(), Expr::lit(Lit::int(1)), Expr::var("x")),
        indoc::indoc! {r#"
            let x = 1
            in x"#}
    )]
    // Let (annotated — set bound_expr.ty to Bool so annotation is printed)
    #[case(
        Expr::let_bind("x", Occurrence::mint(), Expr::lit(Lit::Bool(true)).with_ty(Type::Base(BaseType::Bool)), Expr::var("x")),
        indoc::indoc! {r#"
            let x : Bool = true
            in x"#}
    )]
    // List (empty and non-empty)
    #[case(Expr::list(vec![]), "[]")]
    #[case(
        Expr::list(vec![Expr::lit(Lit::int(1)), Expr::lit(Lit::int(2))]),
        "[1, 2]"
    )]
    // Tuple
    #[case(
        Expr::tuple(vec![Expr::lit(Lit::int(1)), Expr::lit(Lit::int(2))]),
        "(1, 2)"
    )]
    // Record
    #[case(
        TypedExpr::new(TypedExprNode::Record(vec![
            RecordEntry::new("a", Occurrence::mint(), Expr::lit(Lit::int(1))),
            RecordEntry::new("b", Occurrence::mint(), Expr::lit(Lit::int(2))),
        ])),
        "(a: 1, b: 2)"
    )]
    // Case: single always-true guard
    #[case(
        TypedExpr::new(TypedExprNode::Case {
            scrutinee: None,
            branches: vec![Branch { pattern: None, guard: Expr::lit(Lit::Bool(true)), body: Expr::lit(Lit::int(0)) }],
         refuted: Default::default(), }),
        "{ true → 0 }"
    )]
    // Case: two guards (if/else pattern)
    #[case(
        TypedExpr::new(TypedExprNode::Case {
            scrutinee: None,
            branches: vec![
                Branch { pattern: None, guard: Expr::var("x"), body: Expr::lit(Lit::int(1)) },
                Branch { pattern: None, guard: Expr::lit(Lit::Bool(true)), body: Expr::lit(Lit::int(0)) },
            ],
         refuted: Default::default(), }),
        "{ x → 1; true → 0 }"
    )]
    // Lambda whose parameter carries a domain refinement (refinements ride the
    // type lattice; the header renders the refined type via `Display for Type`).
    #[case(
        Expr::lambda(
            "x",
            Occurrence::mint(),
            Type::refined_one(
                Type::Base(BaseType::Int),
                Refinement::born(Rc::new(Expr::lit(Lit::Bool(true))))
            ),
            Expr::var("x"),
        ),
        "λ x : {Int | true} → x"
    )]
    // Aggregate
    #[case(Expr::aggregate(Expr::var("xs"), AggregateKind::Max), "Max(xs)")]
    // Transact, single key: `transact (k = init) { [reads]⇒[writes] over src do body }`
    #[case(
        TypedExpr::new(TypedExprNode::Transact {
            keys: vec![TransactKey {
                name: "i".into(),
                init: Expr::lit(Lit::int(0)), site: None, }],
            writers: vec![WriterSite {
                ordered: false,
                read_keys: vec!["i".into()],
                write_keys: vec!["i".into()],
                source: Expr::var("xs"),
                body: Expr::var("i"),
            }],
            domain: Type::Base(BaseType::Int),
            parameter: None,
            fed_back: Vec::new(),
        }),
        "transact (i = 0) { [i]⇒[i] over xs do i }"
    )]
    // Transact, multiple keys and a multi-key writer footprint
    #[case(
        TypedExpr::new(TypedExprNode::Transact {
            keys: vec![
                TransactKey {
                    name: "x".into(),
                    init: Expr::lit(Lit::int(0)), site: None, },
                TransactKey {
                    name: "y".into(),
                    init: Expr::lit(Lit::int(1)), site: None, },
            ],
            writers: vec![WriterSite {
                ordered: false,
                read_keys: vec!["x".into(), "y".into()],
                write_keys: vec!["x".into(), "y".into()],
                source: Expr::var("xs"),
                body: Expr::tuple(vec![Expr::var("x"), Expr::var("y")]),
            }],
            domain: Type::Base(BaseType::Int),
            parameter: None,
            fed_back: Vec::new(),
        }),
        "transact (x = 0, y = 1) { [x, y]⇒[x, y] over xs do (x, y) }"
    )]
    // Transact, nested: the writers' parameter renders before the keys, because every
    // component below is a morphism of it rather than a closed value.
    #[case(
        TypedExpr::new(TypedExprNode::Transact {
            keys: vec![TransactKey {
                name: "i".into(),
                init: Expr::proj_index(0), site: None, }],
            writers: vec![WriterSite {
                ordered: false,
                read_keys: vec!["i".into()],
                write_keys: vec!["i".into()],
                source: Expr::var("xs"),
                body: Expr::var("i"),
            }],
            domain: Type::Base(BaseType::Int),
            parameter: Some(Type::Tuple(vec![
                Type::Base(BaseType::Int),
                Type::Base(BaseType::Int),
            ])),
            fed_back: Vec::new(),
        }),
        "transact under (Int, Int) (i = .0) { [i]⇒[i] over xs do i }"
    )]
    // LetRec: bindings separated by `; `, `in` continuation as in Let
    #[case(
        Expr::letrec(
            vec![
                (TypedBinding::new_unannotated("x", Occurrence::mint()), Expr::lit(Lit::int(0))),
                (TypedBinding::new_unannotated("y", Occurrence::mint()), Expr::var("x")),
            ],
            Expr::var("y"),
        ),
        indoc::indoc! {r#"
            letrec x = 0; y = x
            in y"#}
    )]
    // LetRec with a resolved binding type: the binder carries ` : ty`
    #[case(
        Expr::letrec(
            vec![(
                TypedBinding { occurrence: Occurrence::mint(),
                    parameter_mode: Default::default(),
                    name: "x".into(),
                    ty: Type::Base(BaseType::Int),
                    user_annotation: None,
                    transparency: BindingTransparency::Transparent, site: None,
                },
                Expr::lit(Lit::int(0)),
            )],
            Expr::var("x"),
        ),
        indoc::indoc! {r#"
            letrec x : Int = 0
            in x"#}
    )]
    fn test_symbolic_expr(#[case] expr: Expr, #[case] expected: &str) {
        assert_eq!(symbolic(&expr), expected);
    }

    // -----------------------------------------------------------------------
    // Projection special-case rendering
    // -----------------------------------------------------------------------

    /// When `Proj` appears as the **function** in an `Apply`, the printer renders
    /// `t ▷ .0` as postfix dot-access `t.0` instead of `t ▷ .0`, keeping
    /// point-free pipeline expressions readable.
    #[test]
    fn test_symbolic_proj_as_function_renders_postfix() {
        // t ▷ .0  →  t.0
        let expr = Expr::apply(Expr::var("t"), Expr::proj_index(0));
        assert_eq!(symbolic(&expr), "t.0");

        // rec ▷ .name  →  rec.name
        let expr = Expr::apply(Expr::var("rec"), Expr::proj_field("name".to_string()));
        assert_eq!(symbolic(&expr), "rec.name");

        // When Proj is in the argument position (unusual), normal ▷ notation is used.
        // .0 ▷ f  →  .0 ▷ f
        let expr = Expr::apply(Expr::proj_index(0), Expr::var("f"));
        assert_eq!(symbolic(&expr), ".0 ▷ f");
    }

    // -----------------------------------------------------------------------
    // Refinement formatting tests
    // -----------------------------------------------------------------------

    // -----------------------------------------------------------------------
    // Complex test: precedence chain + fmt_apply_func + Let body
    // -----------------------------------------------------------------------

    /// Exercises several precedence rules together in one expression:
    ///
    /// - `not a or b`: Not > Or → no parens around `not a` inside Or
    /// - Lambda in Apply func position → parens
    /// - `1 * 2` inside Add → Mul > Add → no parens
    /// - Apply in Let body → Apply > Lowest → no parens
    #[test]
    fn test_symbolic_complex() {
        // let x = not a or b
        // in x ▷ (λ y → y + 1 * 2)
        let expr = Expr::let_bind(
            "x",
            Occurrence::mint(),
            Expr::binop(
                Expr::unary(UnaryOpKind::Not, Expr::var("a")),
                BinOpKind::BoolLogic(LogicKind::Or),
                Expr::var("b"),
            ),
            Expr::apply(
                Expr::var("x"),
                Expr::lambda(
                    "y",
                    Occurrence::mint(),
                    Type::infer(&mut Solver::new()),
                    Expr::binop(
                        Expr::var("y"),
                        BinOpKind::Arithmetic(ArithmeticKind::Add),
                        Expr::binop(
                            Expr::lit(Lit::int(1)),
                            BinOpKind::Arithmetic(ArithmeticKind::Mul),
                            Expr::lit(Lit::int(2)),
                        ),
                    ),
                ),
            ),
        );
        let expected = indoc::indoc! {r#"
            let x = not a or b
            in x ▷ (λ y → y + 1 * 2)"#};
        assert_eq!(symbolic(&expr), expected);
    }
}
