//! Structured binder names. The five ways a name can come to exist are five
//! variants, so the case a site handles is a `match` arm, not a magic-value
//! check on a shared field.
//!
//! * [`Name::Raw`] — what **lowering** builds: a spelling lifted straight from
//!   source, where two distinct binders can share one spelling (Python
//!   reassignment lowers to a shadowing `let`). Identity is the string.
//! * [`Name::Unique`] — a **uniquified source binder**: a binder the user
//!   wrote, given a globally distinct `uid` by uniquification
//!   ([`crate::ccl::uniquify`]). Identity is the `uid`; the `base` is the
//!   source spelling, kept as display metadata. The convention: copies
//!   preserve the `uid`, and nothing mints a fresh `uid` on an
//!   equality-mediated path — so plain structural equality coincides with
//!   α-equivalence, and capture-avoidance can be asserted unreachable. The
//!   payoff of restricting this variant to *source* binders: `base` is always
//!   a real identifier (trustworthy in errors), and "after uniquification
//!   every binder is `Unique`" is a meaningful, checked invariant — every
//!   binder traces to source.
//! * [`Name::Synthetic`] — a **compiler-introduced binder**: a [`Uid`] for
//!   identity (like [`Name::Unique`], from the same fresh-id space) plus a
//!   provenance [`SyntheticKind`] (the tupled binder lambda elimination mints,
//!   a monomorphization specialization, the defer-plumbing names, the solver's
//!   dependent-application binder, a split product's component). It shares everything operational with
//!   `Unique` — globally distinct, capture-free, uid-identity — and differs
//!   only in *provenance*: minted by a pass, not written by the user, so it
//!   carries **no source spelling** (the old mangled string was noise; the
//!   `kind` stem is its whole display). That distinction keeps `Unique`'s
//!   invariant exact (a `Synthetic` at the post-uniquify checkpoint is a bug:
//!   a pass minted too early) and lets code recognize a binder's origin by its
//!   `kind` rather than by parsing a spelling.
//! * [`Name::Reserved`] — a name with **custom semantics** ([`ReservedName`]).
//!   The only one today is the refinement element reference `__elem^𝑛`, indexed by
//!   the refinements between it and the refinement whose element it reads (see
//!   [`crate::ccl::Refinement`]). The index identifies the element, which is what
//!   makes refinement equality plain structural equality of bare predicates.
//!   Uniquification never mints it; substitution shifts it
//!   (`src/ccl/design/type-inference.md`, "A refinement's element is referenced by
//!   index").
//! * [`Name::PiBound`] — a **bound reference to an enclosing function's Pi
//!   binder**, as a de Bruijn index ([`PiRef`]). Not a binder: nothing
//!   introduces one; a reference becomes one when function construction closes
//!   its codomain ([`crate::ccl::subst::close_pi_binder`]) and becomes a name
//!   or a term again when descent or application opens the function
//!   ([`crate::ccl::subst::open_pi_binder`]). Identity is the index, so two
//!   α-variant closed function types are structurally identical — what the solver's
//!   identity sites key on — and the binder's source spelling rides alongside
//!   it as display metadata.
//!
//! Display prints [`Name::base`] — under the convention names are distinct, so
//! the spelling is unambiguous in almost every rendering. `Debug` surfaces the
//! `uid` for [`Name::Unique`].

use crate::ccl::Type;
use crate::ccl::ops::Lit;
use crate::chl_parser::ModulePath;
use crate::chl_parser::ast::{QualifiedName as ParserQualifiedName, Spanned};
use smol_str::SmolStr;
use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

/// A globally-fresh binder identity. Minted only via [`Uid::fresh`]; nothing
/// observes its numeric value (only `uid` *equality*), so non-determinism
/// across process runs is fine — uniqueness is all that matters.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Uid(u64);

static FRESH_UID: AtomicU64 = AtomicU64::new(1);

impl Uid {
    fn fresh() -> Self {
        Uid(FRESH_UID.fetch_add(1, Ordering::Relaxed))
    }
}

impl fmt::Debug for Uid {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

/// A name carrying semantics beyond "a binder." Each variant has a canonical
/// spelling and is constructed only through its dedicated [`Name`] constructor.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReservedName {
    /// A reference to a refinement's element, spelled `__elem`, indexed by the refinements
    /// crossed: `Elem(0)` is the element of the refinement whose predicate holds the
    /// reference, `Elem(n)` the element of the refinement `n` further out. One shared name
    /// per index across every refinement (see the module docs and
    /// [`crate::ccl::Refinement`]).
    Elem(u32),
}

impl ReservedName {
    /// The canonical source-disjoint spelling.
    pub fn spelling(self) -> &'static str {
        match self {
            ReservedName::Elem(_) => "__elem",
        }
    }
}

/// The role of a [`Name::Synthetic`] — which pass minted it and why. The tag
/// *is* the synthetic's only meaning beyond its [`Uid`]: a synthetic carries no
/// source spelling, so this is how code recognizes its provenance, and
/// [`SyntheticKind::stem`] is its whole display.
///
/// Not [`Copy`]: [`SyntheticKind::Mono`] carries the source binding's [`Name`]
/// as provenance, so a kind owns heap data. Clone where a copy is needed.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SyntheticKind {
    /// The tupled binder lambda elimination mints merging `λx→λy→body` into
    /// `λ__pair→…`.
    Pair,
    /// A per-resolved-type specialization of a generalized `let`, from
    /// monomorphization. Carries the **source binding's name** it specializes
    /// (e.g. `f` for an `f__mono`), so a specialization's provenance is read
    /// off its `kind` rather than parsed from a mangled spelling. (Boxed: a
    /// `Name` may itself be a `Synthetic` carrying a `SyntheticKind`, so the
    /// reference must be indirected to keep the type finite-sized.)
    Mono(Box<Name>),
    /// A lambda/binding floated out during channelization.
    FloatedDefer,
    /// The fresh binder the solver mints for a dependent application's
    /// expected Pi type (`(__arg: d) ⇒ result`), discharged to the argument.
    /// Carries the variable the application passes for it, where the argument is
    /// one, so a message writes a type reading the binder with that variable's
    /// spelling. (Boxed for the reason [`SyntheticKind::Mono`] is.)
    SolverArg(Option<Box<Name>>),
    /// An administrative binding minted by A-normalization
    /// ([`crate::ccl::anf`]) to name a compound sub-expression that ANF
    /// requires be atomic in its position.
    AnfTemp,
    /// A binding minted by [`crate::ccl::mut_read`] naming the value a block's
    /// mutable-variable reads denote over one segment.
    MutRead,
    /// The outer binder of a comprehension's encoding
    /// ([`crate::ccl::comprehension`]): the index position the element map is
    /// read at, which the generator sources are then indexed by.
    IterRecord,
    /// The binder [`crate::ccl::opaque_output`] mints for a lambda's result,
    /// annotated with a barrier variable.
    Output,
    /// A checked written result annotation, which may read a mutable value.
    WrittenOutput,
    /// One component of a let-bound tuple or record that holds a function,
    /// bound on its own by the inliner so the function reaches its calls
    /// (`src/ccl/inline.rs`, "Functions held in products").
    Component,
    /// The mutable variable exception elimination gives a loop whose body may raise, holding
    /// the first exception in position order ([`crate::ccl::exceptions`]).
    ExceptionLoop,
    /// The variable lambda elimination binds a `match`'s scrutinee to, so that every arm reads
    /// the one value ([`crate::ccl::lambda_elim`]).
    Scrutinee,
    /// The binder of the collection the top position is: `λ __top : Unit ⤇ ()`, whose one key is
    /// the one position of a scope outside every loop (`src/ccl/design/mutability.md`, "The top
    /// position"). A loop over it is recognized by this binder.
    TopPosition,
    /// The channel a `with begin():` site's requests are fed to, which the site's store iterates
    /// (`crate::ccl::transact_phase`). A value computed from it is a completion of the step that
    /// feeds it (`src/ccl/design/mutability.md`, "A loop step cut at its completions").
    Request,
}

impl SyntheticKind {
    /// The display stem for this kind (e.g. `__pair`). A synthetic renders as
    /// just this — like a [`Name::Unique`]'s `base`, it is ambiguous across
    /// instances on purpose (the [`Uid`] disambiguates, surfaced via `Debug`).
    pub fn stem(&self) -> &'static str {
        match self {
            SyntheticKind::Pair => "__pair",
            SyntheticKind::Mono(_) => "__mono",
            SyntheticKind::FloatedDefer => "__floated",
            SyntheticKind::SolverArg(_) => "__arg",
            SyntheticKind::AnfTemp => "__anf",
            SyntheticKind::MutRead => "__read",
            SyntheticKind::IterRecord => "__iter_record",
            SyntheticKind::Output | SyntheticKind::WrittenOutput => "__output",
            SyntheticKind::Component => "__component",
            SyntheticKind::ExceptionLoop => "__loop",
            SyntheticKind::Scrutinee => "__scrutinee",
            SyntheticKind::TopPosition => "__top",
            SyntheticKind::Request => "__request",
        }
    }
}

/// A reference to an enclosing function's Pi binder: a de Bruijn `index` plus the
/// binder's source spelling.
///
/// **`index` is the identity.** `PartialEq`/`Ord`/`Hash` read it alone, so two
/// α-variant closed types compare equal wherever the solver decides identity,
/// which is the whole point of the locally-nameless representation
/// (`src/ccl/design/type-inference.md`, "A binder reference is stored in one of
/// two forms").
///
/// **`hint` is display metadata**, stamped by the closing walk from the binder
/// it just abstracted. Its job is a type rendered *detached* from the function
/// that binds it: a diagnostic that blames a domain plucked out of a
/// half-assembled function has none to read a spelling off, and a bare `#0`
/// reaching a user says nothing. Two equal `PiRef`s may therefore carry
/// different hints and print differently — the hint never decides anything.
///
/// A rendering that *does* hold the function prefers its own name slot
/// (see [`crate::ccl::symbolic::PiBinderEnv`]): a later pass may rename the
/// binder, which leaves the hint stale and the name slot right.
#[derive(Clone, Debug)]
pub struct PiRef {
    /// Codomain crossings between the reference and the function binding it.
    pub index: u32,
    /// The parameter of a function's parameter list the reference reads
    /// (`FunBinder::Parameters`), or the component of its one input a projection of it reads,
    /// and `None` for a read of the whole input. Part of the identity, as `index` is.
    pub component: Option<u32>,
    /// The binder's spelling where the closing happened. Display only.
    ///
    /// Boxed to keep [`Name`] at the width its `Unique` variant already needs:
    /// an inline `SmolStr` here fits the payload but leaves the enum no niche
    /// for its discriminant, which widens every `Name` in the IR. The
    /// allocation is per distinct closed refinement, not per comparison:
    /// [`RefinementScope`] memoizes on (predicate, enclosing binders).
    ///
    /// [`RefinementScope`]: crate::ccl::subst::RefinementScope
    pub hint: Option<Box<str>>,
}

impl PiRef {
    /// A reference to the function `index` crossings out, with no spelling. Every
    /// reference a conversion mints carries the binder it abstracted
    /// ([`Name::pi_bound`]), so this is for a test naming a reference directly, and
    /// what it exercises is that the spelling decides nothing.
    pub fn bare(index: u32) -> Self {
        PiRef {
            index,
            component: None,
            hint: None,
        }
    }
}

impl PartialEq for PiRef {
    fn eq(&self, other: &Self) -> bool {
        (self.index, self.component) == (other.index, other.component)
    }
}

impl Eq for PiRef {}

impl PartialOrd for PiRef {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for PiRef {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (self.index, self.component).cmp(&(other.index, other.component))
    }
}

impl std::hash::Hash for PiRef {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        (self.index, self.component).hash(state);
    }
}

/// The metadata of a [`Name::Unique`] beyond its spelling.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct UniqueMeta {
    /// The imported module or the run whose top-level member it binds, and `None`
    /// for any other binder: a local, or a member of the root (`docs/modules.md`,
    /// "Names carry their home").
    home: Option<Arc<Home>>,
    /// For the store key of one component of a product cell, the cell's binder and the
    /// component ([`Name::for_cell_part`]).
    cell_part: Option<(Name, crate::ccl::ProjKey)>,
}

/// Where a module's top-level member lives (`docs/modules.md`, "Names carry
/// their home").
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Home {
    /// The shared import of an imported module.
    Import(SharedImport),
    /// A run a `run` statement declares, by its run path.
    Run(RunPath),
}

impl fmt::Display for Home {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Home::Import(shared) => write!(f, "{shared}"),
            Home::Run(run) => write!(f, "{run}"),
        }
    }
}

/// The shared import of an imported module: one per module and distinct set of
/// arguments its imports pass (`docs/chl-spec.md`, "9.2 Imports").
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SharedImport {
    pub module: ModulePath,
    /// Each argument, by its parameter, in parameter-name order.
    pub arguments: Arc<[(SmolStr, KeyArgument)]>,
}

/// An argument an import passes, as its shared import's key holds it: a constant
/// (`docs/chl-spec.md`, "9.2 Imports").
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum KeyArgument {
    Lit(Lit),
    /// An import name, passed as a value of its Module type: the shared import it
    /// reaches.
    Module(SharedImport),
    /// A type, made canonical.
    Type(TypeKey),
}

/// A type argument in a shared import's key: the id [`TypeKeys`] gives every equal
/// canonical type ([`Type::canonical`]), and that type as `Display for Type` writes it.
/// Two type arguments reach one shared import exactly when their canonical types are
/// equal, so the key compares and hashes by the id, and two written alike still reach
/// two. It orders by its spelling, then by the id, so the order of a module's shared
/// imports follows their types rather than which `import` was decided first
/// (`docs/modules.md`, "Linking"). An id means something only among the keys one
/// [`TypeKeys`] gives, which is one compilation's. The type itself stays out of the key,
/// since a [`Name`]'s home holds the key and a type is neither `Send` nor `Sync`.
#[derive(Clone, Debug)]
pub struct TypeKey {
    id: u32,
    written: SmolStr,
}

impl fmt::Display for TypeKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.written)
    }
}

impl PartialEq for TypeKey {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

impl Eq for TypeKey {}

impl std::hash::Hash for TypeKey {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::hash::Hash::hash(&self.id, state);
    }
}

impl PartialOrd for TypeKey {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// Consistent with equality: keys of one id are of one canonical type, so they share a
/// spelling.
impl Ord for TypeKey {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (&self.written, self.id).cmp(&(&other.written, other.id))
    }
}

/// The keys of the type arguments one compilation's imports pass, one per canonical type
/// ([`TypeKey`]).
#[derive(Default)]
pub struct TypeKeys(std::collections::HashMap<Type, TypeKey>);

impl TypeKeys {
    /// The key of the type argument `ty`, which equal types written differently share.
    pub fn key(&mut self, ty: &Type) -> TypeKey {
        let canonical = ty.canonical();
        let id = u32::try_from(self.0.len()).expect("fewer than 2^32 type arguments");
        self.0
            .entry(canonical)
            .or_insert_with_key(|canonical| TypeKey {
                id,
                written: canonical.to_string().into(),
            })
            .clone()
    }
}

impl SharedImport {
    /// The shared import an import of `module` with no arguments reaches.
    #[cfg(test)]
    pub fn of(module: ModulePath) -> Self {
        SharedImport {
            module,
            arguments: Arc::new([]),
        }
    }
}

/// `m`, or `m(port=8080, region="eu")` for a shared import with arguments.
impl fmt::Display for SharedImport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.module)?;
        if self.arguments.is_empty() {
            return Ok(());
        }
        f.write_str("(")?;
        for (i, (parameter, value)) in self.arguments.iter().enumerate() {
            if i > 0 {
                f.write_str(", ")?;
            }
            match value {
                KeyArgument::Lit(Lit::Int(n)) => write!(f, "{parameter}={n}")?,
                KeyArgument::Lit(Lit::String(s)) => write!(f, "{parameter}={s:?}")?,
                KeyArgument::Lit(Lit::Bool(true)) => write!(f, "{parameter}=True")?,
                KeyArgument::Lit(Lit::Bool(false)) => write!(f, "{parameter}=False")?,
                KeyArgument::Lit(Lit::Unit) => {
                    unreachable!("no import argument is the unit constant")
                }
                KeyArgument::Module(shared) => write!(f, "{parameter}={shared}")?,
                KeyArgument::Type(key) => write!(f, "{parameter}={key}")?,
            }
        }
        f.write_str(")")
    }
}

/// The run names from the root to a run, `eu` or `eu::inv`
/// (`docs/chl-spec.md`, "9.1 Vocabulary"). The root's run path is empty.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RunPath(Arc<[SmolStr]>);

impl RunPath {
    /// The run path of the run `name` that the run at `self` declares.
    pub fn child(&self, name: impl Into<SmolStr>) -> RunPath {
        RunPath(self.0.iter().cloned().chain([name.into()]).collect())
    }

    /// The run's own name, the path's last segment, or `None` for the root.
    pub fn last(&self) -> Option<&SmolStr> {
        self.0.last()
    }

    /// Whether this is `outer` or a run `outer` declares, directly or through other runs.
    pub fn is_within(&self, outer: &RunPath) -> bool {
        self.0.starts_with(&outer.0)
    }
}

impl fmt::Display for RunPath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, name) in self.0.iter().enumerate() {
            if i > 0 {
                f.write_str("::")?;
            }
            f.write_str(name)?;
        }
        Ok(())
    }
}

/// A binder or variable name. See the module docs for the five variants.
///
/// Derived `Eq`/`Ord`/`Hash` compare the whole variant. For [`Name::Unique`]
/// that compares `(base, uid, home)` and for [`Name::Synthetic`] `(kind, uid)`,
/// both of which coincide with uid-identity under the convention (a fresh
/// `uid` is minted per binder, copies preserve it, and `home` is set at mint
/// time) — the other fields can never disagree with the `uid`. The `uid`s of a `Unique` and a `Synthetic`
/// are drawn from one space but the two are different variants, so they never
/// collide.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Name {
    /// Lowering's output; identity is the string. See module docs.
    Raw(SmolStr),
    /// A uniquified source binder; identity is `uid`, `base` is the source
    /// spelling kept as display metadata. `meta` is the rest of its display
    /// metadata ([`UniqueMeta`]), `None` for a binder with none. It is set where
    /// the name is minted, so a binder and its uses carry the same one, and it
    /// is behind an `Arc` so it costs `Name` one pointer.
    Unique {
        base: SmolStr,
        uid: Uid,
        meta: Option<Arc<UniqueMeta>>,
    },
    /// A compiler-introduced binder; identity is `uid`, `kind` is its
    /// provenance and whole display (no source spelling — that was noise).
    Synthetic { kind: SyntheticKind, uid: Uid },
    /// A name with custom semantics (currently only `__elem`).
    Reserved(ReservedName),
    /// A bound reference to an enclosing function's Pi binder ([`PiRef`]): the
    /// number of `Fun` codomains crossed between the reference and the function
    /// that binds it, named and unnamed alike (so the index
    /// survives `Type::without_pi_names`), plus the binder's spelling as
    /// display metadata. Assigned at abstraction by
    /// [`crate::ccl::subst::close_pi_binder`]; converted back to a name or a
    /// term by [`crate::ccl::subst::open_pi_binder`] when descent or
    /// application opens the function. Never a binder — no binding site
    /// introduces one, uniquification never mints one, and a substitution
    /// never maps one (a [`crate::ccl::subst::Subst`] domain is free names).
    /// See `src/ccl/design/type-inference.md`, "A binder reference is stored
    /// in one of two forms".
    PiBound(PiRef),
}

impl Name {
    /// A raw lowering name (identity is the string). Reserved spellings must go
    /// through their dedicated constructor instead, or they would compare
    /// unequal to the reserved variant — the `debug_assert` catches that slip.
    pub fn raw(base: impl Into<SmolStr>) -> Self {
        let base = base.into();
        debug_assert!(
            base != ReservedName::Elem(0).spelling(),
            "`{base}` is a reserved spelling — construct it via its Name constructor, not raw()",
        );
        Name::Raw(base)
    }

    /// Mint a uniquified source binder: this source `base` for display, a
    /// globally fresh `uid` for identity. Uniquification's minter — the only
    /// thing that should produce a [`Name::Unique`] (a compiler-introduced
    /// binder is a [`Name::Synthetic`], not this).
    pub fn fresh(base: impl Into<SmolStr>) -> Self {
        Self::fresh_in(base, None)
    }

    /// [`Name::fresh`] for a binder whose home is `home`: the top-level member
    /// `base` of an imported module or a run.
    pub fn fresh_in(base: impl Into<SmolStr>, home: Option<Arc<Home>>) -> Self {
        Name::Unique {
            base: base.into(),
            uid: Uid::fresh(),
            meta: home.map(|home| {
                Arc::new(UniqueMeta {
                    home: Some(home),
                    cell_part: None,
                })
            }),
        }
    }

    /// The store key of `component` of the product cell `root` binds
    /// (`src/ccl/design/mutability.md`, "Product cell keys").
    ///
    /// The key reaches the planner as a history binding, through every pass between the
    /// transaction phase and planning, and its binder is what each of them carries, as a
    /// member's binder carries its home. So the binder records the cell and the component
    /// ([`Self::cell_part`]), and nothing reads them off its spelling. The spelling only keeps
    /// the key's [`Self::field_key`] distinct from every other key's in its store.
    pub(crate) fn for_cell_part(root: &Name, component: &crate::ccl::ProjKey) -> Self {
        let spelled = component
            .runtime_key()
            .replace("%", "%25")
            .replace(":", "%3A");
        Name::Unique {
            base: smol_str::format_smolstr!("__cell.{}.{}", root.base(), spelled),
            uid: Uid::fresh(),
            meta: Some(Arc::new(UniqueMeta {
                home: root.home().cloned().map(Arc::new),
                cell_part: Some((root.clone(), component.clone())),
            })),
        }
    }

    /// The product cell and the component whose store key this binds, for a binder
    /// [`Self::for_cell_part`] minted.
    pub(crate) fn cell_part(&self) -> Option<(&Name, &crate::ccl::ProjKey)> {
        match self {
            Self::Unique {
                meta: Some(meta), ..
            } => meta
                .cell_part
                .as_ref()
                .map(|(root, component)| (root, component)),
            _ => None,
        }
    }

    /// A fresh binder copying `name`'s spelling and metadata: what a pass that
    /// re-mints a binder it copies or renames gives the copy, so the copy keeps
    /// its display and its [`field_key`](Self::field_key). A synthetic binder's copy is
    /// synthetic of the same kind.
    pub fn fresh_like(name: &Name) -> Self {
        match name {
            Name::Unique { base, meta, .. } => Name::Unique {
                base: base.clone(),
                uid: Uid::fresh(),
                meta: meta.clone(),
            },
            Name::Synthetic { kind, .. } => Self::synthetic(kind.clone()),
            other => Self::fresh(other.base()),
        }
    }

    /// The imported module or run whose top-level member this binds, if it
    /// binds one.
    pub fn home(&self) -> Option<&Home> {
        match self {
            Name::Unique {
                meta: Some(meta), ..
            } => meta.home.as_deref(),
            _ => None,
        }
    }

    /// The same kind of binder as `self`, with a globally fresh `uid`: for a rewrite that moves
    /// a binder to where a copy of it may already be bound. A synthetic binder keeps its kind,
    /// which later rules read ([`Self::is_anf_temp`]), a uniquified one keeps its home
    /// ([`Self::fresh_like`]), and a raw one becomes a uniquified binder of its spelling.
    pub fn refreshed(&self) -> Self {
        match self {
            Name::Raw(_) | Name::Unique { .. } => Self::fresh_like(self),
            Name::Synthetic { kind, .. } => Self::synthetic(kind.clone()),
            Name::Reserved(_) | Name::PiBound(_) => {
                unreachable!("`{self}` is never a `let` binder, so nothing renames it")
            }
        }
    }

    /// `__elem`, a reference to the element of the refinement whose predicate holds it
    /// ([`Self::elem_at`] at 0). The refinement is its binder.
    pub fn elem() -> Self {
        Self::elem_at(0)
    }

    /// The element of the refinement `up` refinements out from the one whose predicate holds
    /// the reference.
    pub fn elem_at(up: u32) -> Self {
        Name::Reserved(ReservedName::Elem(up))
    }

    /// Mint a compiler-introduced binder of `kind` with a globally fresh
    /// `uid`. The named wrappers below are the call-site vocabulary.
    fn synthetic(kind: SyntheticKind) -> Self {
        Name::Synthetic {
            kind,
            uid: Uid::fresh(),
        }
    }

    /// The tupled binder merging `λx→λy→…` (lambda elimination).
    pub fn pair() -> Self {
        Self::synthetic(SyntheticKind::Pair)
    }

    /// A monomorphization specialization of the generalized `let` bound to
    /// `source` — its name rides on the `kind` as provenance.
    pub fn mono(source: Name) -> Self {
        Self::synthetic(SyntheticKind::Mono(Box::new(source)))
    }

    /// A lambda/binding floated out during channelization.
    pub fn floated() -> Self {
        Self::synthetic(SyntheticKind::FloatedDefer)
    }

    /// The solver's fresh dependent-application binder
    /// (`(__arg: d) ⇒ result`, discharged to the argument), carrying the variable
    /// passed for it where the argument is one.
    pub fn solver_arg(passed: Option<&Name>) -> Self {
        Self::synthetic(SyntheticKind::SolverArg(passed.cloned().map(Box::new)))
    }

    /// A-normalization's fresh binder for a compound sub-expression hoisted
    /// out of a position ANF requires be atomic.
    pub fn anf_temp() -> Self {
        Self::synthetic(SyntheticKind::AnfTemp)
    }

    /// A fresh binder for the outer index position of a comprehension's
    /// encoding ([`crate::ccl::comprehension`]).
    pub fn iter_record() -> Self {
        Self::synthetic(SyntheticKind::IterRecord)
    }

    /// The binder naming the value a block's mutable-variable reads denote over
    /// one segment ([`crate::ccl::mut_read`]).
    pub fn mut_read() -> Self {
        Self::synthetic(SyntheticKind::MutRead)
    }

    /// The binder for a lambda's result under a barrier-variable annotation
    /// ([`crate::ccl::opaque_output`]).
    pub fn output() -> Self {
        Self::synthetic(SyntheticKind::Output)
    }

    /// A written result annotation after inference has checked its value-read semantics.
    pub fn written_output() -> Self {
        Self::synthetic(SyntheticKind::WrittenOutput)
    }

    /// Is this a binder [`crate::ccl::anf`] minted for a hoisted
    /// sub-expression?
    pub fn is_anf_temp(&self) -> bool {
        matches!(
            self,
            Name::Synthetic {
                kind: SyntheticKind::AnfTemp,
                ..
            }
        )
    }

    /// Is this the binder [`crate::ccl::mut_read`] mints for a read segment?
    ///
    /// Asked by [`crate::ccl::mut_read::unbind`], which substitutes one back
    /// past the write that ended its segment.
    pub fn is_mut_read(&self) -> bool {
        matches!(
            self,
            Name::Synthetic {
                kind: SyntheticKind::MutRead,
                ..
            }
        )
    }

    /// Is this an inferred or written compiler output binding?
    ///
    /// Asked by [`crate::ccl::opaque_output::output_body`].
    /// The variable exception elimination gives a loop whose body may raise.
    pub fn exception_loop() -> Self {
        Self::synthetic(SyntheticKind::ExceptionLoop)
    }

    /// Is this the variable exception elimination gives a loop whose body may raise?
    pub fn is_exception_loop(&self) -> bool {
        matches!(
            self,
            Name::Synthetic {
                kind: SyntheticKind::ExceptionLoop,
                ..
            }
        )
    }

    pub fn is_output(&self) -> bool {
        matches!(
            self,
            Name::Synthetic {
                kind: SyntheticKind::Output | SyntheticKind::WrittenOutput,
                ..
            }
        )
    }

    /// A binder for one component of a split product (the inliner's
    /// `SyntheticKind::Component`).
    pub fn component() -> Self {
        Self::synthetic(SyntheticKind::Component)
    }

    /// The variable a `match`'s scrutinee is bound to in lambda elimination
    /// ([`SyntheticKind::Scrutinee`]).
    pub fn scrutinee() -> Self {
        Self::synthetic(SyntheticKind::Scrutinee)
    }

    /// The binder of the top position's collection ([`SyntheticKind::TopPosition`]).
    pub fn top_position() -> Self {
        Self::synthetic(SyntheticKind::TopPosition)
    }

    /// The channel a site's requests are fed to ([`SyntheticKind::Request`]).
    pub fn request() -> Self {
        Self::synthetic(SyntheticKind::Request)
    }

    /// Is this the channel a site's requests are fed to ([`SyntheticKind::Request`])?
    pub fn is_request(&self) -> bool {
        matches!(
            self,
            Name::Synthetic {
                kind: SyntheticKind::Request,
                ..
            }
        )
    }

    /// Is this the binder of the top position's collection ([`SyntheticKind::TopPosition`])?
    pub fn is_top_position(&self) -> bool {
        matches!(
            self,
            Name::Synthetic {
                kind: SyntheticKind::TopPosition,
                ..
            }
        )
    }

    /// The display spelling. Total over every variant; never use it for an
    /// identity decision — that is what `Name` equality is for, and for a
    /// [`Name::PiBound`] the spelling is metadata that identity ignores
    /// outright ([`PiRef`]).
    ///
    /// A hint-less [`Name::PiBound`] has no spelling to give, and the bare `#`
    /// it falls back to reads as a name while dropping the index that carries
    /// the whole content. Every reference a conversion mints carries the binder
    /// it abstracted ([`Name::pi_bound`]), so the case is [`PiRef::bare`]'s
    /// alone — a test naming a reference directly. The assertion holds that:
    /// a caller wanting the index wants [`Display`](fmt::Display) (`#0`), which
    /// needs a formatter and so cannot be answered here.
    pub fn base(&self) -> &str {
        match self {
            Name::Raw(s) => s,
            Name::Unique { base, .. } => base,
            Name::Synthetic { kind, .. } => kind.stem(),
            Name::Reserved(r) => r.spelling(),
            Name::PiBound(r) => {
                debug_assert!(
                    r.hint.is_some(),
                    "a hint-less PiBound has no base spelling: `#` would read as a name and \
                     drops the index — render it through Display instead",
                );
                r.hint.as_deref().unwrap_or("#")
            }
        }
    }

    /// The decision-record field a `defer`'s reply rides, for the `index`-th feed
    /// to it in one writer body.
    ///
    /// Double-underscored because the field shares a record with the mutable
    /// variables, which are labeled by the author's own spelling
    /// ([`field_key`](Self::field_key)). A tap named `to_<defer>_<n>` collided
    /// with a variable of that spelling, and the record's last writer won: the
    /// variable's read resolved to the tap. User code cannot bind a
    /// double-underscore name ([`source_spelling`](Self::source_spelling)), so
    /// minting into that namespace rules the collision out rather than checking
    /// for it.
    pub fn defer_tap_field(&self, index: usize) -> crate::ccl::Label {
        crate::ccl::Label::new(format!("__to_{}_{}", self.base(), index))
    }

    /// The spelling this binder has in the source, or `None` for one the
    /// compiler minted.
    ///
    /// The spelling is the test because user code cannot bind a
    /// double-underscore name, which the minted prefixes already rely on. A minted binder's identity is its uid,
    /// and which uid it gets depends on how many the passes before it minted, so
    /// nothing outside one compilation can address it.
    ///
    /// Two callers need exactly this distinction: a binder a reader can go to
    /// ([`crate::inspector_model`]'s binder sites) and a binding whose name can
    /// address state across a version swap
    /// ([`VarPath`](crate::interpreter::operator_conversion::VarPath)).
    pub fn source_spelling(&self) -> Option<&str> {
        match self {
            Name::Unique { base, .. } if !base.starts_with("__") => Some(base),
            _ => None,
        }
    }

    /// Return the uid-free label of the record field a binder names: a mutable
    /// variable's in its store, and a sink's in the program's outputs. A top-level
    /// binder of a run is labeled in its run ([`crate::ccl::Label::in_run`]), and one
    /// of a shared import in the shared import ([`crate::ccl::Label::in_import`]).
    ///
    /// Labels must be distinct within the consuming history record. Generated reply taps
    /// use `defer_tap_field`'s reserved namespace; record/key-map construction sites
    /// debug-assert distinctness. `PiBound` is a reference, not a valid field-label binder.
    ///
    /// Hashing cannot normalize a uid after it becomes string content. See
    /// `src/ccl/design/diffing.md`,
    /// "A name rendered into a string is past the point uid-robustness applies".
    pub fn field_key(&self) -> crate::ccl::Label {
        match self {
            // Not a binder, so no mutable variable is ever declared at one and
            // no record field is ever labeled by one.
            Name::PiBound(_) => {
                unreachable!("a PiBound is a reference, not a binder; it labels no field")
            }
            // A member of a run is labeled in its run, `eu::stock`, and one of a
            // shared import in it, `scaled(scale=3)::total`, so the variables of two
            // runs or two shared imports of one module keep distinct histories.
            Name::Unique { base, .. } if let Some(home) = self.home() => match home {
                Home::Run(run) => crate::ccl::Label::in_run(run.clone(), base.clone()),
                Home::Import(shared) => crate::ccl::Label::in_import(shared.clone(), base.clone()),
            },
            _ => crate::ccl::Label::new(self.base()),
        }
    }

    /// A fresh binder whose [`Self::field_key`] is `label`: one spelled as the label,
    /// homed in the label's run or shared import when it has one.
    pub fn fresh_for_field(label: &crate::ccl::Label) -> Self {
        let home = label
            .run()
            .map(|run| Home::Run(run.clone()))
            .or_else(|| label.import().map(|shared| Home::Import(shared.clone())))
            .map(Arc::new);
        Self::fresh_in(label.name(), home)
    }

    /// Is this a raw (un-uniquified) lowering name? The "still needs minting"
    /// sentinel uniquification keys on.
    pub fn is_raw(&self) -> bool {
        matches!(self, Name::Raw(_))
    }

    /// Is this the element of the refinement whose predicate holds it?
    pub fn is_elem(&self) -> bool {
        self.elem_index() == Some(0)
    }

    /// The refinements crossed to the element this reads, if it reads one.
    pub fn elem_index(&self) -> Option<u32> {
        match self {
            Name::Reserved(ReservedName::Elem(up)) => Some(*up),
            _ => None,
        }
    }

    /// A reference to the enclosing function `index` crossings out, spelled by
    /// `binder` — what [`crate::ccl::subst::close_pi_binder`] mints when it
    /// abstracts `binder`.
    pub fn pi_bound(index: u32, binder: &Name) -> Self {
        Name::PiBound(PiRef {
            index,
            component: None,
            hint: Some(binder.base().into()),
        })
    }

    /// A reference to component `component` of the input of the function `index` crossings
    /// out, a `FunBinder::Parameters` naming it `binder`.
    pub fn pi_component(index: u32, component: u32, binder: &Name) -> Self {
        Name::PiBound(PiRef {
            index,
            component: Some(component),
            hint: Some(binder.base().into()),
        })
    }

    /// [`pi_bound`](Self::pi_bound) with no spelling — for a site holding no
    /// binder to read one off. Equal to any `PiBound` at the same index.
    pub fn pi_bound_bare(index: u32) -> Self {
        Name::PiBound(PiRef::bare(index))
    }

    /// The de Bruijn index if this is a [`Name::PiBound`] reference.
    pub fn pi_bound_index(&self) -> Option<u32> {
        match self {
            Name::PiBound(r) => Some(r.index),
            _ => None,
        }
    }

    /// The component a [`Name::PiBound`] reference reads, if it reads one.
    pub fn pi_bound_component(&self) -> Option<u32> {
        match self {
            Name::PiBound(r) => r.component,
            _ => None,
        }
    }

    /// Is this the tupled binder lambda elimination mints ([`SyntheticKind::Pair`])?
    /// Used to assert that this `Uid::fresh()`-minted binder never survives into
    /// an equality-compared predicate *term* (see [`crate::ccl::planning`]).
    pub fn is_synthetic_pair(&self) -> bool {
        matches!(
            self,
            Name::Synthetic {
                kind: SyntheticKind::Pair,
                ..
            }
        )
    }
}

impl From<&str> for Name {
    fn from(s: &str) -> Self {
        Name::raw(s)
    }
}

impl From<String> for Name {
    fn from(s: String) -> Self {
        Name::raw(s)
    }
}

impl From<&String> for Name {
    fn from(s: &String) -> Self {
        Name::raw(s.clone())
    }
}

impl From<&Name> for Name {
    fn from(n: &Name) -> Self {
        n.clone()
    }
}

/// Prints the bare base (see module docs); the `uid` surfaces only through
/// [`Debug`]. A [`Name::PiBound`] prints the binder's spelling when it carries
/// one and its index (`#0`) when it does not — the one variant whose display
/// needs a formatter.
impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Name::PiBound(PiRef {
                index,
                component,
                hint: None,
            }) => match component {
                None => write!(f, "#{index}"),
                Some(j) => write!(f, "#{index}.{j}"),
            },
            Name::Reserved(ReservedName::Elem(up)) if *up > 0 => write!(f, "__elem^{up}"),
            // An imported module's or a run's member renders qualified, in every
            // module's diagnostics alike.
            Name::Unique { base, .. } if let Some(home) = self.home() => {
                write!(f, "{home}::{base}")
            }
            _ => f.write_str(self.base()),
        }
    }
}

/// A name as a module writes it, through the qualifiers before it: `f`, or
/// `cart::total`. It is a [`ParserQualifiedName`]'s segments without their
/// spans, so it can key a map, and it can spell a name no source writes:
/// `lib::dep::f`, the member `f` of `dep` as a module importing `lib` reaches
/// it. A reference lowers to the raw name its segments join with `::`
/// ([`Self::raw`]), which the scope a run is uniquified in maps to the binder
/// it reaches (`raw_scope` in `src/ccl/lower/modules/link.rs`).
///
/// The empty name spells nothing. It is what a module's own Module-typed
/// parameter's entries are spelled under (`Qualifier::view_base`).
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub struct QualifiedName(Vec<SmolStr>);

impl QualifiedName {
    /// The spelling of the name `name` alone.
    pub fn new(name: impl Into<SmolStr>) -> Self {
        QualifiedName(vec![name.into()])
    }

    /// `q` as written.
    pub fn of(q: &ParserQualifiedName) -> Self {
        QualifiedName(
            q.qualifier
                .iter()
                .chain([&q.name])
                .map(|segment| segment.node.clone())
                .collect(),
        )
    }

    /// The spelling of `name` through this one: `cart` and `total` spell
    /// `cart::total`.
    pub fn child(&self, name: impl Into<SmolStr>) -> Self {
        let mut segments = self.0.clone();
        segments.push(name.into());
        QualifiedName(segments)
    }

    /// The spelling of `segments`, as written.
    pub fn of_segments(segments: &[Spanned<SmolStr>]) -> Self {
        QualifiedName(
            segments
                .iter()
                .map(|segment| segment.node.clone())
                .collect(),
        )
    }

    /// This spelling without the segments of `prefix` before it, if it starts
    /// with them and has more: `c::count` under `c` is `count`.
    pub fn strip_prefix(&self, prefix: &QualifiedName) -> Option<QualifiedName> {
        let rest = self.0.strip_prefix(prefix.0.as_slice())?;
        (!rest.is_empty()).then(|| QualifiedName(rest.to_vec()))
    }

    /// The first segment, and the spelling of the rest, empty for one segment.
    pub fn split_first(&self) -> Option<(&SmolStr, QualifiedName)> {
        let (first, rest) = self.0.split_first()?;
        Some((first, QualifiedName(rest.to_vec())))
    }

    /// Whether it has no segment: the prefix of a spelling a module writes
    /// alone.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// `rest` spelled through this one.
    pub fn then(&self, rest: &QualifiedName) -> Self {
        QualifiedName(self.0.iter().chain(&rest.0).cloned().collect())
    }

    /// Its segments, outermost qualifier first.
    pub fn segments(&self) -> &[SmolStr] {
        &self.0
    }

    /// The raw name a reference with this spelling lowers to.
    pub fn raw(&self) -> Name {
        Name::raw(self.to_string())
    }

    /// The raw name `raw`, written in the module this spelling reaches, as a
    /// raw name spelled through this one: `m` and `limit` give `m::limit`.
    pub fn qualify(&self, raw: &str) -> Name {
        Name::raw(format!("{self}::{raw}"))
    }
}

impl fmt::Display for QualifiedName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0.join("::"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn raw_names_compare_by_string() {
        assert_eq!(Name::raw("x"), Name::raw("x"));
        assert_ne!(Name::raw("x"), Name::raw("y"));
    }

    #[test]
    fn unique_names_are_distinct_despite_shared_base() {
        let a = Name::fresh("x");
        let b = Name::fresh("x");
        assert_ne!(a, b);
        assert_ne!(a, Name::raw("x")); // a Unique is never a Raw
        assert_eq!(a, a.clone()); // copies preserve identity
    }

    #[test]
    fn reserved_is_one_shared_name() {
        assert_eq!(Name::elem(), Name::elem());
        assert!(Name::elem().is_elem());
        assert!(!Name::raw("y").is_elem());
        // A Raw spelled like the reserved name is still a different variant
        // (and only reachable in release; debug_assert guards construction).
        assert_ne!(Name::elem(), Name::Raw("__elem".into()));
    }

    #[test]
    fn synthetics_are_uid_identity_with_a_kind_stem() {
        // Each mint is its own binder; the stem is the whole (ambiguous)
        // display, the uid disambiguates.
        assert_ne!(Name::pair(), Name::pair());
        let p = Name::pair();
        assert_eq!(p, p.clone()); // copies preserve identity
        assert_eq!(Name::pair().base(), "__pair");
        assert_eq!(Name::mono(Name::raw("f")).base(), "__mono");
        // The `kind` carries the source binding it specializes (provenance).
        assert!(matches!(
            Name::mono(Name::raw("f")),
            Name::Synthetic {
                kind: SyntheticKind::Mono(src),
                ..
            } if *src == Name::raw("f")
        ));
        assert_eq!(Name::floated().base(), "__floated");
        assert_eq!(Name::solver_arg(None).base(), "__arg");
        // Different kinds never collide even if uids ever coincided.
        assert!(matches!(
            Name::solver_arg(None),
            Name::Synthetic {
                kind: SyntheticKind::SolverArg(_),
                ..
            }
        ));
        // A source binder spelled like a stem is a different variant.
        assert_ne!(Name::solver_arg(None), Name::fresh("__arg"));
    }

    #[test]
    fn display_prints_base_debug_surfaces_uid() {
        assert_eq!(Name::fresh("acc").to_string(), "acc");
        assert_eq!(Name::elem().to_string(), "__elem");
        assert_eq!(Name::pair().to_string(), "__pair");
        // Debug (derived) keeps the variant and the uid visible for diagnostics.
        assert_eq!(format!("{:?}", Name::raw("x")), "Raw(\"x\")");
        assert!(format!("{:?}", Name::fresh("x")).contains("uid"));
    }
}
