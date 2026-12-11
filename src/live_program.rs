//! Replacing a running program with a new version of its source, and running
//! several versions of it side by side as branches.
//!
//! A [`LiveProgram`] is the process's branch table: a named entry per branch,
//! each holding its version number, its branch origin, its compiled version
//! and the operators that version runs
//! (`src/ccl/design/program-evolution.md`, "The branch table"). A reload swaps
//! one branch's version for its next; the new version inherits that branch's
//! sources and sinks and whichever of its operators compute the same thing, and
//! everything else is rebuilt. Branch-and-reload creates a branch by the same
//! reload taken against its parent's version, and delete removes one.
//!
//! # What a reload may change
//!
//! Its logic freely, and its sources and sinks by addition: a version may open a
//! source or a sink the running program does not have and serves it as soon as
//! the swap completes, and one it stops serving is retired. What it may not do is
//! break the continuity of state — see [`reload`](LiveProgram::reload).
//!
//! # What survives it
//!
//! Every `Let` binding, every `Transact` store and every iteration input whose
//! computation is unchanged, together with what that computation has
//! accumulated. The structural diff of the two versions' trees
//! ([`diff`](crate::ccl::diff::diff)) says which node of the new tree stands
//! where each node of the old one did, and conversion keeps the operator
//! recorded at a corresponding node rather than building a second one — so an
//! accumulator the reload did not touch keeps its accumulation, and a fold
//! partway through a collection keeps its place. Reuse is hereditary: an
//! operator is kept only when every binding it reads was kept too, so a
//! carried-forward operator is never left reading a subgraph the reload rebuilt.
//!
//! A variable keeps its value even where its logic was edited. Its store is
//! rebuilt, and each variable it still declares is seeded from what the retired
//! version left it holding, so the new rule governs from the swap onwards without
//! discarding what came before. Neither how much a reload reuses nor what it
//! carries depends on how many reloads preceded it: a kept binding hands on
//! everything recorded under it, which is what keeps a variable declared inside a
//! function body carried across a reload that rebuilt nothing around it.
//!
//! A binding compiled under an iteration is rebuilt regardless. Its operator is
//! parameterized by an iteration input that is not part of the term, so the term
//! does not identify it.

use std::sync::RwLock;
use std::{
    collections::{HashMap, HashSet},
    fmt,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
};

use crate::ccl::load::LoadedProgram;
use crate::ccl::{
    Expr,
    context::{
        CompileError, CompiledProgram, GlobalContext, Phase, compile_program, compile_replacement,
        render_errors,
    },
    diff::diff,
};
use crate::chl_parser::SourceMap;
use crate::control_port::phase_spelling;
use crate::interpreter::{
    Consumer, DataSink, Value,
    dispatcher::{Ended, Refused, RunObserver, Targets},
    operator_conversion::{OperatorMap, ReuseTally, StateConflict, UnreadableInput, VarPath},
    sinks::ProducerSlot,
    tile_operators::{FanOut, TileProducer},
    tiling::Tile,
};

/// The branch a request that names none addresses: a control-port verb without
/// a branch segment, the single-branch accessors, and the unlabelled output of
/// the binary's driver. The process starts with a branch of this name, and the
/// name means whichever branch holds it, so once that branch is deleted a
/// branch created under the name takes its place.
pub const MAIN_BRANCH: &str = "main";

/// Builds the consumer that wakes the driver for a program's `main` output.
///
/// Called once per version: each compilation subscribes its own.
pub type MainConsumerFactory<'a> = &'a dyn Fn() -> Box<dyn Consumer>;

/// Whether `name` is spelled as a branch name may be: a non-empty run of ASCII
/// letters, digits, `-` and `_`, which is what one path segment of the control
/// port carries.
pub fn is_branch_name(name: &str) -> bool {
    !name.is_empty()
        && name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_')
}

/// The `<parent>@<n>` a branch was created from.
///
/// Recorded once, at creation, and read by no reload, so it can name a version
/// its parent has since replaced or a branch since deleted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Origin {
    pub parent: String,
    pub version: u64,
}

impl fmt::Display for Origin {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}@{}", self.parent, self.version)
    }
}

/// One branch's entry: its branch origin, its version number, its version,
/// and the operators it holds.
struct Branch {
    name: String,
    /// `None` for the branch the process starts with, which was not created by
    /// branch-and-reload.
    origin: Option<Origin>,
    /// The current version's number.
    version: u64,
    /// Every version this entry has installed, from the one it was created at,
    /// with the tally of the reload that installed it.
    history: Vec<(u64, ReuseTally)>,
    /// The current version. Its files are the only ones the entry keeps.
    program: CompiledProgram,
    /// The `main` output's producer, held out of `program.outputs` so the other
    /// outputs stay borrowable while the driver pulls it. `None` for a sink
    /// program and for a torn-down version.
    main_producer: Option<Box<dyn TileProducer>>,
    /// Whether the dispatcher has released `main` whole, after which later plans omit it.
    main_finished: bool,
    /// Whether every sink output has reached a terminal tile. Latched, because
    /// [`CompiledProgram::done`] fires once.
    sinks_done: bool,
    /// The operators this branch holds, by the node of its version's tree each
    /// was built from. An operator lives as long as some entry's operator map
    /// holds it.
    operator_map: OperatorMap,
}

impl Branch {
    /// Every producer registered with a data source that this branch holds:
    /// the ones its current version's compilation registered, and the ones under
    /// the operators its operator map holds. What a source's start for a replacement's
    /// new producers is taken from (`src/ccl/design/program-evolution.md`,
    /// "Routes across branches").
    fn source_producers(&self) -> HashSet<String> {
        let mut producers = self.operator_map.source_producers();
        producers.extend(self.program.source_producers.iter().cloned());
        producers
    }

    /// Drop this version's subscriptions, keeping the tree it was built from.
    ///
    /// Clearing the outputs ends this version's dispatch. The outputs are the
    /// only strong owners of this version's sink consumers: an operator the next
    /// version carries forward reaches them only through a weak handle, so once
    /// they are dropped it wakes nothing, and a pull already queued finds no
    /// producer ([`SinkConsumer`](crate::interpreter::SinkConsumer)).
    ///
    /// Each sink consumer belongs to exactly one entry, because it is built by
    /// the compilation of one version and branch-and-reload builds the new
    /// branch's own rather than sharing its parent's
    /// (`src/ccl/design/program-evolution.md`, "A branch is created by
    /// branch-and-reload"). So a teardown drops all of this entry's.
    /// [`LiveProgram::debug_assert_sink_consumers_unshared`] checks that.
    ///
    /// The tree stays because the reload diffs against it and the compile of
    /// the replacement keys reuse on it.
    fn tear_down(&mut self) {
        self.main_producer = None;
        self.program.outputs.clear();
    }

    /// Install `program` as this entry's version, holding `operator_map`.
    fn install(&mut self, program: CompiledProgram, operator_map: OperatorMap, reuse: ReuseTally) {
        let (program, main_producer) = driving(program);
        self.program = program;
        self.main_producer = main_producer;
        self.operator_map = operator_map;
        self.version += 1;
        self.history.push((self.version, reuse));
        self.main_finished = false;
        self.sinks_done = false;
        // The new graph has subscribed and nothing has pulled it yet.
    }
}

/// Move `program`'s `main` producer out of its outputs, so the driver can pull
/// it while the other outputs stay borrowable.
fn driving(mut program: CompiledProgram) -> (CompiledProgram, Option<Box<dyn TileProducer>>) {
    let main_producer = program.main_mut().and_then(|o| o.producer.take());
    (program, main_producer)
}

/// The `main` producers a run takes out of its branches, each in the slot the run reads it
/// through, which it puts back into their branches when it drops: when the run returns, and when it
/// unwinds, so a panic in the run loses no branch's `main`.
struct TakenMains<'b> {
    branches: &'b mut [Branch],
    mains: Vec<(usize, ProducerSlot, Arc<MainOutput>)>,
}

impl Drop for TakenMains<'_> {
    fn drop(&mut self) {
        for (at, slot, output) in self.mains.drain(..) {
            let branch = &mut self.branches[at];
            // The run's frames have dropped before this one, so nothing borrows the slot; a borrow
            // that still did would make a second panic while unwinding, which aborts.
            let Ok(mut slot) = slot.try_write() else {
                debug_assert!(false, "no frame of a finished run borrows a `main` slot");
                continue;
            };
            branch.main_producer = slot.take();
            branch.main_finished |= output.finished.load(Ordering::Relaxed);
        }
    }
}

/// A branch's `main` output in a dispatched run ([`LiveProgram::run`]): it hands each answer to
/// the branch's printer and records whether a terminal one is durable, after which no run pulls
/// the output again. It answers [`DataSink::durable_through`], [`DataSink::flush`] and
/// [`DataSink::consumes_whole_rows`] as the printer does, so the sink breaker releases an answer's
/// rows only once the printer has made the answer durable.
struct MainOutput {
    print: Arc<dyn DataSink>,
    /// Whether the printer took a terminal answer. The sink breaker flushes after every terminal
    /// send (`SinkBreaker::terminal_sent`), and the flush sets `finished`.
    terminal: AtomicBool,
    /// Whether the printer has made a terminal answer durable.
    finished: AtomicBool,
}

impl DataSink for MainOutput {
    fn process(&self, tile: &Tile) -> Result<(), crate::interpreter::SinkError> {
        self.print.process(tile)?;
        if tile.is_terminal() {
            self.terminal.store(true, Ordering::Relaxed);
        }
        Ok(())
    }

    fn consumes_whole_rows(&self) -> bool {
        self.print.consumes_whole_rows()
    }

    fn durable_through(&self) -> Option<u64> {
        self.print.durable_through()
    }

    fn flush(&self) -> Result<(), crate::interpreter::SinkError> {
        self.print.flush()?;
        if self.terminal.load(Ordering::Relaxed) {
            self.finished.store(true, Ordering::Relaxed);
        }
        Ok(())
    }
}

/// One row of [`LiveProgram::branches`], rendered as `/branches` prints it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BranchSummary {
    pub name: String,
    /// The current version number.
    pub version: u64,
    /// The branch origin: `None` for the branch the process starts with.
    pub origin: Option<Origin>,
    /// How many distinct fan-outs the entry's operator map holds, sink
    /// consumers not counted.
    pub operators: usize,
    /// How many of those some other entry also holds.
    pub shared: usize,
}

impl fmt::Display for BranchSummary {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let from = self
            .origin
            .as_ref()
            .map_or_else(|| "-".to_string(), Origin::to_string);
        write!(
            f,
            "{}\tversion={}\tfrom={from}\toperators={}\tshared={}",
            self.name, self.version, self.operators, self.shared,
        )
    }
}

/// Why a `/diff`, a `/reload` or a branch creation refused a version.
#[derive(Debug)]
pub enum ReloadError {
    /// The version does not compile. Each error's span names a file of the
    /// version's own [`SourceMap`].
    Compile(Vec<CompileError>),
    /// The version cannot replace its predecessor: the reason, already
    /// rendered, since it points at no one span of the version.
    Refused(String),
    /// The predecessor's version no longer compiles, so nothing can be compared
    /// against it. Its errors' spans name files of the predecessor's map, so
    /// they are held rendered against that map.
    RunningVersion(String),
}

impl ReloadError {
    /// The refusal as text, rendering compile errors against `sources`, the map of
    /// the version that was refused.
    pub fn render(&self, sources: &SourceMap) -> String {
        match self {
            ReloadError::Compile(errs) => render_errors(errs, sources),
            ReloadError::Refused(reason) => format!("error: {reason}\n"),
            ReloadError::RunningVersion(rendered) => {
                format!("error: the running version no longer compiles:\n{rendered}")
            }
        }
    }
}

impl From<Vec<CompileError>> for ReloadError {
    fn from(errs: Vec<CompileError>) -> Self {
        ReloadError::Compile(errs)
    }
}

/// Why a branch operation did nothing.
#[derive(Debug)]
pub enum BranchError {
    /// The table holds no branch of that name. The control port answers 404.
    Unknown(String),
    /// The table refuses the operation, and the string says why: a name that
    /// is malformed or already held, or the last branch's deletion. The control
    /// port answers 400.
    Refused(String),
    /// The version a reload or a creation installs is refused. The control
    /// port answers 400.
    Reload(ReloadError),
    /// A durable run has served the named branch. It cannot reload or supply a new branch
    /// ([`OperatorMap::refuse_durable_run`],
    /// [`served_by_a_durable_run`](crate::interpreter::durability::served_by_a_durable_run)).
    /// The control port answers 400.
    DurableRun(String),
}

impl From<ReloadError> for BranchError {
    fn from(e: ReloadError) -> Self {
        BranchError::Reload(e)
    }
}

impl From<Vec<CompileError>> for BranchError {
    fn from(errs: Vec<CompileError>) -> Self {
        BranchError::Reload(ReloadError::Compile(errs))
    }
}

/// The process's branch table, and the verbs that change what runs.
///
/// Every branch runs from the moment it is created. The table is never empty:
/// `main@1` is created with the process, and the last branch cannot be deleted.
/// Dropping the table drops every branch's program, which stops its sinks.
#[must_use = "dropping a `LiveProgram` stops every branch's sinks: hold it for as long as the \
              program should run"]
pub struct LiveProgram {
    /// Every branch the table holds, in creation order.
    branches: Vec<Branch>,
    /// The last version number of every deleted name the table does not hold
    /// again. A branch created under that name continues from it.
    tombstones: HashMap<String, u64>,
}

/// What one accepted reload did.
pub struct ReloadReport {
    /// The rendered difference between the two versions, and nothing else: the
    /// report below is a second answer about the same pair, not part of it.
    pub diff: String,
    /// How much of the replaced version's graph the new one kept.
    pub reuse: ReuseTally,
    /// The loops this version adds that begin above the beginning of what they
    /// read. Empty for a reload that adds no loop over a consumed input, which
    /// is every reload of a program whose collections are built rather than
    /// read.
    pub unreadable: Vec<UnreadableInput>,
}

/// What one accepted [`LiveProgram::create_branch`] did.
pub struct Created {
    /// The new branch's name and first version number.
    pub name: String,
    pub version: u64,
    /// The branch origin it was created with.
    pub from: Origin,
    /// The creating reload's report.
    pub report: ReloadReport,
}

/// What one [`LiveProgram::diff_against`] question answered.
///
/// The two answers a [`ReloadReport`] carries, minus what only a reload can say,
/// so `/diff` and `/reload` render alike and an author reads the report before
/// the swap in the shape it will have after it.
pub struct DiffReport {
    /// The rendered difference between the two versions.
    pub diff: String,
    /// The loops the new version adds that would begin above the beginning of
    /// what they read.
    pub unreadable: Vec<UnreadableInput>,
}

/// What a difference reads as where there is none.
fn no_difference(phase: Phase) -> String {
    format!("no difference at phase {}\n", phase_label(phase))
}

/// How a reply names `phase`: the `phase=` spelling a request names it by, and
/// the enum's name for a phase the control port does not offer, which only a
/// caller in this crate can ask at.
fn phase_label(phase: Phase) -> String {
    phase_spelling(phase).map_or_else(|| format!("{phase:?}"), str::to_string)
}

/// The loops that begin above the beginning of their input, one per line, and
/// the empty string for none.
///
/// One renderer for both replies, so the note reads the same whether `/diff`
/// raised it before a swap or `/reload` reported it after. It ends a reply
/// rather than opening one: what changed is the answer, and this is the caveat
/// on it.
pub fn render_unreadable(unreadable: &[UnreadableInput]) -> String {
    unreadable.iter().map(|u| format!("\n{u}")).collect()
}

/// How `loaded` differs from `previous` at `phase`, or `None` where the two
/// are identical.
///
/// The difference alone. What a reload additionally reports rides its
/// [`ReloadReport`] rather than this string, so that a reply carrying both
/// neither says the report twice nor compiles the planned tree twice to derive
/// it.
///
/// Compiles both sides against the running sources and sinks, which opens
/// nothing and leaves every branch untouched: a route the registry does not
/// hold is named rather than opened
/// ([`Endpoints::Inherited`](crate::ccl::lower::Endpoints::Inherited)).
///
/// Every error returned renders against `loaded`'s sources, as the callers
/// render them. Recompiling `previous` could fail too, and its errors' spans
/// name files of `previous`, whose [`FileId`]s mean nothing in `loaded`'s. So
/// those are rendered here, against their own map, and returned as one
/// [`ReloadError::RunningVersion`].
///
/// [`FileId`]: crate::chl_parser::FileId
fn difference(
    ctx: &GlobalContext,
    previous: &LoadedProgram,
    loaded: &LoadedProgram,
    phase: Phase,
) -> Result<Option<String>, ReloadError> {
    let old = ctx
        .sources_and_sinks()
        .compile_to(previous, phase)
        .map_err(|errs| ReloadError::RunningVersion(render_errors(&errs, previous.sources())))?;
    let new = ctx.sources_and_sinks().compile_to(loaded, phase)?;
    let d = diff(&old, &new);
    if d.is_identical() {
        return Ok(None);
    }
    Ok(Some(format!(
        "phase {}: {} divergence(s), {} shared root(s)\n\n{d}",
        phase_label(phase),
        d.divergences().len(),
        d.shared_roots().len(),
    )))
}

/// The refusal of a version that cannot take over the state its predecessor
/// holds, as one diagnostic.
fn state_refusal(conflicts: &[StateConflict]) -> ReloadError {
    // Two failures, and they are opposite ways round: state the running
    // program holds that this version cannot take over, and state this
    // version asks for that no running program holds. They read as
    // separate paragraphs because the remedy for one says nothing about
    // the other.
    let (absent, unseatable): (Vec<&StateConflict>, Vec<&StateConflict>) =
        conflicts.iter().partition(|c| {
            matches!(
                c,
                StateConflict::NoPredecessor { .. } | StateConflict::Undecided { .. }
            )
        });
    // A swap reports both of its directions, and they render the same.
    let render = |group: &[&StateConflict]| {
        let mut lines: Vec<String> = group.iter().map(|c| c.to_string()).collect();
        lines.sort();
        lines.dedup();
        lines.join(", ")
    };
    let mut paragraphs: Vec<String> = Vec::new();
    if !unseatable.is_empty() {
        // Naming the declarations is the fix for a positional clash, and
        // it is not one an author would guess from the other refusals.
        let remedy = if unseatable.iter().any(|c| {
            matches!(
                c,
                StateConflict::Moved { .. } | StateConflict::LoadFromAnonymous { .. }
            )
        }) {
            "\nBind each of those declarations to its own name — `a = f(…)` rather than a \
             bare `f(…)` — and a reload can follow them wherever they move, and a \
             `@LoadFrom` can say which one it reads."
        } else if unseatable
            .iter()
            .any(|c| matches!(c, StateConflict::NominalState { .. }))
        {
            "\nA reload does not yet compare a nominal type's declaration with its \
             predecessor's, so it refuses every variable whose type mentions one, an \
             unchanged declaration included."
        } else if unseatable
            .iter()
            .any(|c| matches!(c, StateConflict::LoadFromAt { .. }))
        {
            // The declaration's annotation is what the value is read
            // at, so it has to state the whole of what the running
            // program holds rather than the part this version uses.
            "\nThe annotation on a `@LoadFrom` declaration is the shape the value is read at, so \
             it has to state the whole of what the running program holds."
        } else {
            ""
        };
        paragraphs.push(format!(
            "this version cannot take over state the running program is holding: {}. \
A value carries forward into the same variable at the same type, or into what a `@LoadFrom` reads \
it into, and only where the source says which variable it belongs to.\n\
Nothing else is refused: logic may change freely, endpoints may come and go, and a variable \
may move between loops.{remedy}",
            render(&unseatable),
        ));
    }
    if !absent.is_empty() {
        // The two have different remedies: a name nothing declares is a
        // source to fix, while a name declared but undecided is a value
        // the running program has not produced, which no edit to this
        // version reaches.
        // Each remedy that applies is rendered: picking one leaves the other's
        // names carrying advice that does not answer for them.
        let mut remedy = String::new();
        if absent
            .iter()
            .any(|c| matches!(c, StateConflict::NoPredecessor { .. }))
        {
            remedy.push_str(
                "\nA source containing `@LoadFrom` is an upgrade of a specific \
                 predecessor; with the migration taken out it starts from nothing \
                 like any other.",
            );
        }
        if absent
            .iter()
            .any(|c| matches!(c, StateConflict::Undecided { .. }))
        {
            remedy.push_str(
                "\nA store nothing reads is never driven, so it decides no value to \
                 hand on. Reading the variable somewhere in the running program is \
                 what gives it one.",
            );
        }
        paragraphs.push(format!(
            "this version reads state the running program does not hold: {}.{remedy}",
            render(&absent),
        ));
    }
    ReloadError::Refused(paragraphs.join("\n\n"))
}

/// What a reload checks before anything is torn down, and what it reports.
struct Checked {
    diff: String,
    unreadable: Vec<UnreadableInput>,
}

impl LiveProgram {
    /// Compile `loaded` and subscribe it as `main@1`.
    pub fn start(
        ctx: &mut GlobalContext,
        loaded: &LoadedProgram,
        main_consumer: MainConsumerFactory<'_>,
    ) -> Result<Self, Vec<CompileError>> {
        let program = compile_program(ctx, loaded, main_consumer())?;
        let (program, main_producer) = driving(program);
        let main = Branch {
            name: MAIN_BRANCH.to_string(),
            origin: None,
            version: 1,
            // A first compilation keeps nothing, so its tally is `0` kept of
            // everything it bound.
            history: vec![(1, ctx.reuse())],
            program,
            main_producer,
            main_finished: false,
            sinks_done: false,
            operator_map: ctx.take_operator_map(),
        };
        Ok(LiveProgram {
            branches: vec![main],
            tombstones: HashMap::new(),
        })
    }

    /// The index of the branch named `name`.
    fn index_of(&self, name: &str) -> Result<usize, BranchError> {
        self.branches
            .iter()
            .position(|b| b.name == name)
            .ok_or_else(|| BranchError::Unknown(name.to_string()))
    }

    /// The compiled program branch `name` runs, with its version number.
    ///
    /// The number changes on every accepted reload of the branch and on its
    /// creation after a delete, and is never repeated under the name: a
    /// re-created branch continues from its tombstone. So a change in the
    /// number is a change in the program.
    pub fn program(&self, name: &str) -> Option<(u64, &CompiledProgram)> {
        let at = self.index_of(name).ok()?;
        let branch = &self.branches[at];
        Some((branch.version, &branch.program))
    }

    /// Branch `name`'s `main` output's producer, for a driver to pull.
    pub fn main_producer_mut(&mut self, name: &str) -> Option<&mut Box<dyn TileProducer>> {
        let at = self.index_of(name).ok()?;
        self.branches[at].main_producer.as_mut()
    }

    /// Run every branch through one dispatcher until `observer` breaks or every live source
    /// yields everything: one plan over each branch's sink outputs and each branch's `main` output
    /// that has not delivered its terminal answer. `print` builds the sink a branch's `main`
    /// answers go to, from the branch's name.
    ///
    /// One run plans every branch together because branches share operators: a store or a `Memo`
    /// two branches hold is one breaker, which one plan places once.
    ///
    /// # Errors
    ///
    /// Where the planner refuses the table ([`run_program`](crate::interpreter::dispatcher::run_program)). The run then ran nothing
    /// and placed nothing.
    ///
    /// # Panics
    ///
    /// Where the run panics. Each branch keeps its `main` producer, and what else an unwind leaves
    /// is in `src/interpreter/design-dispatcher.md`, "A run that unwinds".
    pub fn run(
        &mut self,
        morsel_rows: usize,
        print: &dyn Fn(&str) -> Arc<dyn DataSink>,
        observer: &mut dyn RunObserver,
    ) -> Result<Ended, Refused> {
        self.run_matching(morsel_rows, print, observer, |_| true)
    }

    /// Drive one branch in tests that model another branch's readers lagging behind.
    #[cfg(any(test, feature = "test-helpers"))]
    pub fn run_branch(
        &mut self,
        name: &str,
        morsel_rows: usize,
        print: &dyn Fn(&str) -> Arc<dyn DataSink>,
        observer: &mut dyn RunObserver,
    ) -> Result<Ended, Refused> {
        assert!(
            self.index_of(name).is_ok(),
            "the test drives an existing branch"
        );
        self.run_matching(morsel_rows, print, observer, |branch| branch == name)
    }

    fn run_matching(
        &mut self,
        morsel_rows: usize,
        print: &dyn Fn(&str) -> Arc<dyn DataSink>,
        observer: &mut dyn RunObserver,
        include: impl Fn(&str) -> bool,
    ) -> Result<Ended, Refused> {
        let mut targets = Targets::default();
        let mut taken = TakenMains {
            branches: &mut self.branches,
            mains: Vec::new(),
        };
        for at in 0..taken.branches.len() {
            let branch = &taken.branches[at];
            if !include(&branch.name) {
                continue;
            }
            targets.add_sinks(&branch.program);
            if branch.main_finished || branch.main_producer.is_none() {
                continue;
            }
            let output = Arc::new(MainOutput {
                print: print(&branch.name),
                terminal: AtomicBool::new(false),
                finished: AtomicBool::new(false),
            });
            // Held by `taken` from the moment it leaves its branch.
            let producer = taken.branches[at].main_producer.take();
            let slot: ProducerSlot = Arc::new(RwLock::new(producer));
            taken.mains.push((at, slot.clone(), output.clone()));
            targets.add_main(&taken.branches[at].program, slot, output);
        }
        targets.run(morsel_rows, observer)
    }

    /// Whether every branch has finished: its `main` output, where it has one,
    /// and every sink output, where it has any. The process exits then.
    ///
    /// Polls each branch's [`CompiledProgram::done`] and latches `sinks_done`
    /// for the branches that have just finished, so it changes state as it reads.
    pub fn poll_finished(&mut self) -> bool {
        let mut all = true;
        for branch in &mut self.branches {
            let has_sinks = branch.program.sinks().next().is_some();
            if has_sinks && !branch.sinks_done && branch.program.done.try_recv().is_ok() {
                branch.sinks_done = true;
            }
            let main_done = branch.main_producer.is_none() || branch.main_finished;
            all &= main_done && (!has_sinks || branch.sinks_done);
        }
        all
    }

    /// Check that no other entry's outputs hold a sink consumer entry `at`'s
    /// outputs hold, which is what lets [`Branch::tear_down`] stop all of its
    /// own by dropping them.
    fn debug_assert_sink_consumers_unshared(&self, at: usize) {
        if !cfg!(debug_assertions) {
            return;
        }
        let consumers = |b: &Branch| {
            b.program
                .outputs
                .iter()
                .filter_map(|o| o.sink_consumer.clone())
                .collect::<Vec<_>>()
        };
        let own = consumers(&self.branches[at]);
        for (i, other) in self.branches.iter().enumerate() {
            if i == at {
                continue;
            }
            for theirs in consumers(other) {
                debug_assert!(
                    !own.iter().any(|mine| Arc::ptr_eq(mine, &theirs)),
                    "each sink consumer belongs to exactly one entry, but `{}` and `{}` share one",
                    self.branches[at].name,
                    other.name,
                );
            }
        }
    }

    /// Every branch, in creation order.
    pub fn branches(&self) -> Vec<BranchSummary> {
        let held: Vec<Vec<Arc<FanOut>>> = self
            .branches
            .iter()
            .map(|b| b.operator_map.operators())
            .collect();
        self.branches
            .iter()
            .enumerate()
            .map(|(at, b)| {
                let shared = held[at]
                    .iter()
                    .filter(|fan| {
                        held.iter().enumerate().any(|(other, ops)| {
                            other != at && ops.iter().any(|o| Arc::ptr_eq(o, fan))
                        })
                    })
                    .count();
                BranchSummary {
                    name: b.name.clone(),
                    version: b.version,
                    origin: b.origin.clone(),
                    operators: held[at].len(),
                    shared,
                }
            })
            .collect()
    }

    /// `/branches`'s reply: one line per branch, fields separated by a tab.
    pub fn render_branches(&self) -> String {
        self.branches().iter().map(|b| format!("{b}\n")).collect()
    }

    /// `/branch/<name>/info`'s reply: the branch's `/branches` line, a
    /// blank line, one line per version of the entry with the tally of the
    /// reload that installed it, a blank line, and the current version's source.
    pub fn render_info(&self, name: &str) -> Result<String, BranchError> {
        let at = self.index_of(name)?;
        let summary = &self.branches()[at];
        let branch = &self.branches[at];
        let versions: String = branch
            .history
            .iter()
            .map(|(n, ReuseTally { kept, bound })| format!("{n}\tkept={kept}/{bound}\n"))
            .collect();
        let sources = branch.program.sources();
        Ok(format!(
            "{summary}\n\n{versions}\n{}",
            sources.text(sources.root())
        ))
    }

    /// A weak handle on every operator branch `name`'s entry holds.
    ///
    /// Weak so that asking keeps nothing alive: a handle that no longer upgrades
    /// is an operator no entry holds, which has been freed.
    pub fn held_operators(&self, name: &str) -> Option<Vec<std::sync::Weak<FanOut>>> {
        let at = self.index_of(name).ok()?;
        Some(
            self.branches[at]
                .operator_map
                .operators()
                .iter()
                .map(Arc::downgrade)
                .collect(),
        )
    }

    /// The value each of branch `name`'s mutable variables holds, read off the
    /// stores its entry holds.
    pub fn held_state(&self, name: &str) -> Option<HashMap<VarPath, Value>> {
        let at = self.index_of(name).ok()?;
        Some(self.branches[at].operator_map.live_state())
    }

    /// Answer what `/diff/<branch>` asks: how `loaded` differs from branch
    /// `name`'s current version at `phase`, which is what its reload diffs
    /// against, and what reloading it would report. Changes nothing.
    pub fn diff_against(
        &self,
        ctx: &GlobalContext,
        name: &str,
        loaded: &LoadedProgram,
        phase: Phase,
    ) -> Result<DiffReport, BranchError> {
        let at = self.index_of(name)?;
        let branch = &self.branches[at];
        // A version identical to the running one declares the same variables, so
        // none of them is new and the report is empty without being asked.
        let Some(diff) = difference(ctx, &branch.program.loaded, loaded, phase)? else {
            return Ok(DiffReport {
                diff: no_difference(phase),
                unreadable: Vec::new(),
            });
        };
        // A reload reports off the planned tree it is about to build. A question
        // has no such tree, so it compiles one — at `Phase::Planning` whatever
        // phase the difference was asked at, and without opening ports, which is
        // what separates asking from doing.
        let planned = ctx
            .sources_and_sinks()
            .compile_to(loaded, Phase::Planning)?;
        Ok(DiffReport {
            diff,
            unreadable: ctx
                .unreadable_inputs(&branch.operator_map, &branch.program.ast, &planned)
                .map_err(|_| {
                    BranchError::Refused(format!(
                        "branch `{name}` has no exact record of the missing input positions\n"
                    ))
                })?,
        })
    }

    /// Answer what `/diff/<a>/<b>` asks: how branch `b`'s current version
    /// differs from branch `a`'s at `phase`. Changes nothing.
    ///
    /// The difference alone: the report of loops that begin above their input
    /// belongs to a reload, and no reload takes one branch's version to the
    /// other's.
    pub fn diff_between(
        &self,
        ctx: &GlobalContext,
        a: &str,
        b: &str,
        phase: Phase,
    ) -> Result<String, BranchError> {
        let from = &self.branches[self.index_of(a)?].program.loaded;
        let to = &self.branches[self.index_of(b)?].program.loaded;
        // `b`'s version is a running one too, so its errors are rendered against
        // its own map, as `difference` renders `a`'s.
        let diff = difference(ctx, from, to, phase).map_err(|e| match e {
            ReloadError::Compile(errs) => {
                ReloadError::RunningVersion(render_errors(&errs, to.sources()))
            }
            other => other,
        })?;
        Ok(diff.unwrap_or_else(|| no_difference(phase)))
    }

    /// Everything a reload does before it tears anything down: the difference,
    /// the compile to [`Phase::Planning`] that binds the ports the new version
    /// adds, the state-takeover guard against `predecessor`, and the report of
    /// loops that begin above their input.
    ///
    /// On `Err` every branch is untouched and still serving, and the ports the
    /// compile bound are handed back.
    fn check(
        ctx: &mut GlobalContext,
        previous: &LoadedProgram,
        previous_ast: &Expr,
        predecessor: &OperatorMap,
        loaded: &LoadedProgram,
    ) -> Result<Checked, ReloadError> {
        let diff = difference(ctx, previous, loaded, Phase::Channelize)?
            .unwrap_or_else(|| no_difference(Phase::Channelize));
        // This compile binds the ports the new version adds, keeps the listeners, and registers
        // no route. A compile that names its addresses would skip binding, so binding here refuses
        // a port already in use while the running graph is whole, rather than after it is torn
        // down. Refusing below hands the ports back.
        let planned = ctx
            .sources_and_sinks_mut()
            .compile_to_opening(loaded, Phase::Planning)
            .inspect_err(|_| ctx.sources_and_sinks_mut().release_unrouted_ports())?;
        // What the new version can take over is read off its planned tree,
        // before anything is built from it, so a version that would lose a value
        // or change its type is refused while every branch is whole.
        let conflicts = ctx.state_conflicts(predecessor, &planned);
        if !conflicts.is_empty() {
            ctx.sources_and_sinks_mut().release_unrouted_ports();
            return Err(state_refusal(&conflicts));
        }
        // Read before teardown, off the same planned tree the guard used, so this
        // and `/diff` answer alike and neither has to walk a graph that is gone.
        let unreadable = ctx
            .unreadable_inputs(predecessor, previous_ast, &planned)
            .expect("a handover checks for durable operators before planning");
        Ok(Checked { diff, unreadable })
    }

    /// The union of the routes every branch's version binds, the one at
    /// `except` left out.
    fn routes_bound_except(&self, except: Option<usize>) -> HashSet<String> {
        self.branches
            .iter()
            .enumerate()
            .filter(|(at, _)| Some(*at) != except)
            .flat_map(|(_, b)| b.program.routes.iter().cloned())
            .collect()
    }

    /// Replace branch `name`'s version with the one `loaded` describes, as
    /// version `n + 1` of that branch.
    ///
    /// The new version is diffed against the branch's own running version, the
    /// state guard runs against the branch's own variables, and the compile is
    /// offered the branch's own entry (`src/ccl/design/program-evolution.md`,
    /// "A reload diffs against the branch's own version"). No other entry
    /// changes: an operator this branch drops that another entry holds stays
    /// alive and running.
    ///
    /// Rejected when the new version cannot **take over the state**: every
    /// mutable variable the branch holds a value for must be one the new version
    /// still declares or loads, at the same type, so that its value is seeded
    /// rather than discarded. Those are the refusals [`StateConflict`] names.
    /// Everything else is allowed: logic freely, sources and sinks by addition,
    /// and a variable moving to another loop, which seeds with the value it held
    /// and counts positions in whatever it now iterates.
    ///
    /// Refused where a durable run has served the branch's version
    /// ([`BranchError::DurableRun`]).
    ///
    /// On `Err` every branch is untouched and still serving: both the compile to
    /// [`Phase::Planning`] and the guard run before anything is torn down. That
    /// compile binds the ports the new version adds, so an address it cannot
    /// bind is one of the errors raised here rather than a failure of the
    /// compile that installs the version, which runs after the teardown and has
    /// nothing to reject to. A refusal hands those ports back.
    ///
    /// The guard's tree is compiled separately from the one that gets built.
    /// `run_frontend` goes from source to a stop phase and nothing continues a
    /// stopped tree into operator conversion, so checking before tearing down
    /// means compiling twice — see `src/ccl/design/program-evolution.md`,
    /// "Order of a reload".
    ///
    /// # Panics
    ///
    /// Panics if the real compile fails after the [`Phase::Planning`] one
    /// succeeded, because the branch is already torn down, which is not a state
    /// to hand back to a caller as a rejection. The real compile runs the
    /// `Planning` one's passes over the same program and then operator
    /// conversion. In the passes they share, the two differ only in the routes
    /// the version adds: the `Planning` compile binds their ports and lowers each
    /// to an `UnopenedRoute`, and the real compile registers each on the listener
    /// the registry holds, which cannot fail. Operator conversion runs only in
    /// the real compile, so a program it refuses
    /// (`ConversionError::Unsupported`) panics here.
    pub fn reload(
        &mut self,
        ctx: &mut GlobalContext,
        name: &str,
        loaded: &LoadedProgram,
        main_consumer: MainConsumerFactory<'_>,
    ) -> Result<ReloadReport, BranchError> {
        let at = self.index_of(name)?;
        self.refuse_durable_run(at)?;
        let checked = {
            let branch = &self.branches[at];
            Self::check(
                ctx,
                &branch.program.loaded,
                &branch.program.ast,
                &branch.operator_map,
                loaded,
            )?
        };

        // Where this branch's producers stopped, read while they all exist:
        // tearing the graph down drops its outputs' producers, and a producer's
        // release record dies with the producer.
        ctx.carry_release_from(&self.branches[at].source_producers());
        let bound_elsewhere = self.routes_bound_except(Some(at));
        self.debug_assert_sink_consumers_unshared(at);
        let branch = &mut self.branches[at];
        branch.tear_down();
        // The offer holds the branch's operators until conversion is over, as a
        // single program's reload always has; the entry takes the new operator
        // map once the compile is done.
        let previous = std::mem::take(&mut branch.operator_map);
        ctx.offer_predecessor(&previous)
            .expect("the reload refused a version a durable run has served before the teardown");
        drop(previous);
        // The tree the torn-down graph was built from is still here — a teardown
        // drops the producers, not the program — so the compile below can be
        // told which of its nodes the offer already has an operator for.
        let program = compile_replacement(
            ctx,
            loaded,
            main_consumer(),
            &branch.program.ast,
            &bound_elsewhere,
        )
        .expect("a version that compiled to Planning must compile to operators");
        let reuse = ctx.reuse();
        branch.install(program, ctx.take_operator_map(), reuse);
        Ok(ReloadReport {
            diff: checked.diff,
            reuse,
            unreadable: checked.unreadable,
        })
    }

    /// Create branch `name` from branch `parent`'s current version and reload
    /// it with `loaded`, as one step (`src/ccl/design/program-evolution.md`, "A
    /// branch is created by branch-and-reload").
    ///
    /// The reload takes the parent's version as its predecessor: the difference,
    /// the state guard and the correspondence are all taken against the parent,
    /// and the compile is offered the parent's operator map by reference. The
    /// map lists the same operators afterwards. Building the offer reopens each
    /// fan-out it holds, which drops dead slots and resets `inspect` bookkeeping,
    /// while live slots keep their guards ([`OperatorMap::handover`]). Each
    /// operator the new version keeps is the parent's, subscribed through one
    /// more fan-out slot, and each store it rebuilds is seeded from the value the
    /// parent's variable holds now. The new version
    /// builds its own sink consumers, so nothing of the parent's is torn down.
    ///
    /// The copy of the parent's entry the doc describes is never materialized:
    /// until its reload a copy computes and sends exactly what its parent does,
    /// so building the reload straight off the parent's entry is the same step
    /// with nothing to undo on a refusal.
    ///
    /// Refused when `name` is not a branch name or is already in the table, and
    /// for everything a reload refuses; `Unknown` for a parent the table does
    /// not hold. A refusal leaves no entry and every branch serving.
    ///
    /// # Panics
    ///
    /// As [`reload`](Self::reload).
    pub fn create_branch(
        &mut self,
        ctx: &mut GlobalContext,
        name: &str,
        parent: &str,
        loaded: &LoadedProgram,
        main_consumer: MainConsumerFactory<'_>,
    ) -> Result<Created, BranchError> {
        if !is_branch_name(name) {
            return Err(BranchError::Refused(format!(
                "`{name}` is not a branch name: use ASCII letters, digits, `-` and `_`\n"
            )));
        }
        if self.index_of(name).is_ok() {
            return Err(BranchError::Refused(format!(
                "branch `{name}` already exists\n"
            )));
        }
        let from = self.index_of(parent)?;
        self.refuse_durable_run(from)?;
        let checked = {
            let p = &self.branches[from];
            Self::check(
                ctx,
                &p.program.loaded,
                &p.program.ast,
                &p.operator_map,
                loaded,
            )?
        };

        let bound_elsewhere = self.routes_bound_except(None);
        let p = &self.branches[from];
        ctx.carry_release_from(&p.source_producers());
        ctx.offer_predecessor(&p.operator_map)
            .expect("the creation refused a parent a durable run has served before the compile");
        let program = compile_replacement(
            ctx,
            loaded,
            main_consumer(),
            &p.program.ast,
            &bound_elsewhere,
        )
        .expect("a version that compiled to Planning must compile to operators");
        let reuse = ctx.reuse();
        let origin = Origin {
            parent: p.name.clone(),
            version: p.version,
        };
        let version = self.tombstones.remove(name).unwrap_or(0) + 1;
        let (program, main_producer) = driving(program);
        self.branches.push(Branch {
            name: name.to_string(),
            origin: Some(origin.clone()),
            version,
            history: vec![(version, reuse)],
            program,
            main_producer,
            main_finished: false,
            sinks_done: false,
            operator_map: ctx.take_operator_map(),
        });
        Ok(Created {
            name: name.to_string(),
            version,
            from: origin,
            report: ReloadReport {
                diff: checked.diff,
                reuse,
                unreadable: checked.unreadable,
            },
        })
    }

    /// Check the map and the output roots before teardown. A branch without a
    /// shared operator can still hold a captured output.
    fn refuse_durable_run(&self, at: usize) -> Result<(), BranchError> {
        let branch = &self.branches[at];
        let refused = || BranchError::DurableRun(branch.name.clone());
        branch
            .operator_map
            .refuse_durable_run()
            .map_err(|_| refused())?;
        let served = |producer: &dyn TileProducer| {
            crate::interpreter::durability::served_by_a_durable_run(producer)
        };
        let main = branch.main_producer.as_deref().is_some_and(served);
        let sinks = branch
            .program
            .outputs
            .iter()
            .filter_map(|output| output.sink_consumer.as_ref())
            .any(|consumer| {
                consumer
                    .producer_slot()
                    .read()
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .as_deref()
                    .is_some_and(served)
            });
        match main || sinks {
            true => Err(refused()),
            false => Ok(()),
        }
    }

    /// Delete branch `name`'s entry and leave its tombstone
    /// (`src/ccl/design/program-evolution.md`, "Deleting a branch").
    ///
    /// Its outputs are dropped, which stops its sink consumers, and its
    /// operators are freed where no other entry holds them; a freed producer's
    /// `Drop` returns its release record to the source it read. Every route no
    /// remaining branch binds is retired. The branches created from it keep
    /// running what they hold, and their branch origin still names it.
    ///
    /// Refused for the last branch in the table; `Unknown` for a name the table
    /// does not hold. Returns the version number the tombstone keeps.
    pub fn delete_branch(
        &mut self,
        ctx: &mut GlobalContext,
        name: &str,
    ) -> Result<u64, BranchError> {
        let at = self.index_of(name)?;
        if self.branches.len() == 1 {
            return Err(BranchError::Refused(format!(
                "`{name}` is the last branch in the table and cannot be deleted\n"
            )));
        }
        self.debug_assert_sink_consumers_unshared(at);
        let mut removed = self.branches.remove(at);
        removed.tear_down();
        let version = removed.version;
        drop(removed);
        self.tombstones.insert(name.to_string(), version);
        let still_bound = self.routes_bound_except(None);
        ctx.retire_routes_absent_from(&still_bound);
        Ok(version)
    }
}

#[cfg(test)]
mod tests {
    use std::sync::{Arc, Mutex, PoisonError};

    use super::*;
    use crate::interpreter::SinkError;

    /// A printer that makes its answers durable only at a flush, and rejects a terminal answer or
    /// a flush where told to.
    #[derive(Default)]
    struct Printer {
        reject_terminal: bool,
        reject_flush: bool,
        // shared-state-ok: the test printer's own counts, which only the breaker that sends to it
        // reaches.
        counts: Mutex<(u64, u64)>,
    }

    impl Printer {
        /// How many answers it was sent, and how many of them are durable.
        fn counts(&self) -> (u64, u64) {
            *self.counts.lock().unwrap_or_else(PoisonError::into_inner)
        }
    }

    impl DataSink for Printer {
        fn process(&self, tile: &Tile) -> Result<(), SinkError> {
            if self.reject_terminal && tile.is_terminal() {
                return Err(SinkError("the terminal answer is rejected".to_owned()));
            }
            self.counts.lock().unwrap_or_else(PoisonError::into_inner).0 += 1;
            Ok(())
        }

        fn durable_through(&self) -> Option<u64> {
            Some(self.counts().1)
        }

        fn flush(&self) -> Result<(), SinkError> {
            if self.reject_flush {
                return Err(SinkError("the flush is rejected".to_owned()));
            }
            let mut counts = self.counts.lock().unwrap_or_else(PoisonError::into_inner);
            counts.1 = counts.0;
            Ok(())
        }
    }

    /// An observer that never ends a run before it is done.
    struct ToTheEnd;

    impl RunObserver for ToTheEnd {
        fn drained(&mut self, _: bool) -> std::ops::ControlFlow<()> {
            std::ops::ControlFlow::Continue(())
        }
    }

    fn started() -> (GlobalContext, LiveProgram) {
        let mut ctx = GlobalContext::default();
        let live = LiveProgram::start(&mut ctx, &LoadedProgram::test("[1, 2, 3]"), &|| {
            Box::new(|| {})
        })
        .unwrap_or_else(|errors| panic!("the program compiles: {errors:?}"));
        (ctx, live)
    }

    /// A durable branch answers a diff and keeps serving after it refuses a
    /// reload and a branch creation. A captured root suffices without a fan-out.
    #[rstest::rstest]
    #[case::over_a_binding(
        indoc::indoc! {"
            out = test_sink()
            xs = [1, 2, 3]
            out << [x + 1 for x in xs]
        "},
        indoc::indoc! {"
            out = test_sink()
            xs = [1, 2, 3]
            out << [x + 2 for x in xs]
        "},
        Some("Function [ 2, 3, 4 ]"),
        true, None
    )]
    #[case::with_no_marked_fan_out("[1, 2, 3]", "[1, 2, 4]", None, false, None)]
    #[case::over_a_loop(
        indoc::indoc! {"
            out = test_sink()
            xs = [1, 2, 3]
            total := 0
            for x in xs:
                total += x
            out << total
        "},
        indoc::indoc! {"
            out = test_sink()
            xs = [1, 2, 3]
            total := 0
            count := 0
            for x in xs:
                total += x
                count += 1
            out << total + count
        "},
        Some("6"),
        true, Some(3)
    )]
    fn a_durable_branch_answers_a_diff_but_refuses_a_reload_and_a_creation(
        #[case] text: &str,
        #[case] next: &str,
        #[case] sink_answer: Option<&str>,
        #[case] marked_fan_out: bool,
        #[case] missing: Option<u64>,
    ) {
        use crate::interpreter::durability::{CheckpointCommitter, DurableRun};
        let mut ctx = GlobalContext::default();
        let out = ctx.register_test_sink("out");
        let no_main: MainConsumerFactory<'_> = &|| Box::new(|| {});
        let mut live = LiveProgram::start(&mut ctx, &LoadedProgram::test(text), no_main)
            .unwrap_or_else(|errors| panic!("the program compiles: {errors:?}"));
        // The run's roots: each sink's producer slot, and the `main` producer, which the branch
        // holds outside a slot and takes back once the start has captured it.
        let main: ProducerSlot = Arc::new(RwLock::new(live.branches[0].main_producer.take()));
        let mut roots: Vec<ProducerSlot> = live.branches[0]
            .program
            .outputs
            .iter()
            .filter_map(|output| output.sink_consumer.as_ref())
            .map(|consumer| consumer.producer_slot().clone())
            .collect();
        if main.read().expect("no test panics").is_some() {
            roots.push(main.clone());
        }
        let committer = Arc::new(CheckpointCommitter::in_memory());
        let durable_run =
            DurableRun::start(committer.clone(), 0, &roots).expect("empty storage starts a run");
        live.branches[0].main_producer = main.write().expect("no test panics").take();
        assert_eq!(
            live.held_operators(MAIN_BRANCH)
                .expect("the table holds `main`")
                .iter()
                .filter_map(std::sync::Weak::upgrade)
                .any(|fan| fan.in_durable_run()),
            marked_fan_out,
            "the map holds a marked fan-out"
        );
        let next = LoadedProgram::test(next);
        let refused = |result: Result<(), BranchError>| match result {
            Err(BranchError::DurableRun(name)) => name == MAIN_BRANCH,
            _ => false,
        };
        let report = live
            .diff_against(&ctx, MAIN_BRANCH, &next, Phase::Planning)
            .expect("a diff before the first release needs no lost position");
        assert!(
            report.unreadable.is_empty(),
            "the input still starts at its first row"
        );
        assert!(refused(
            live.reload(&mut ctx, MAIN_BRANCH, &next, no_main).map(drop)
        ));
        assert!(refused(
            live.create_branch(&mut ctx, "copy", MAIN_BRANCH, &next, no_main)
                .map(drop)
        ));
        assert_eq!(live.branches().len(), 1, "the creation left no entry");
        assert_eq!(
            live.program(MAIN_BRANCH).map(|(version, _)| version),
            Some(1),
            "the branch runs the version it ran"
        );
        // The run's passes read its roots, and the `main` slot is empty again.
        drop(durable_run);
        let print = Arc::new(Printer::default());
        live.run(1, &|_| print.clone(), &mut ToTheEnd)
            .unwrap_or_else(|refused| panic!("{refused}"));
        committer.flush();
        if let Some(n) = missing {
            use crate::interpreter::operator_conversion::MissingRegion;
            let mut fresh = GlobalContext::default();
            let _sink = fresh.register_test_sink("out");
            let recovered = LiveProgram::start(&mut fresh, &LoadedProgram::test(text), no_main)
                .unwrap_or_else(|errors| panic!("the same program compiles: {errors:?}"));
            let roots = recovered.branches[0]
                .program
                .outputs
                .iter()
                .filter_map(|output| output.sink_consumer.as_ref())
                .map(|consumer| consumer.producer_slot().clone())
                .collect::<Vec<_>>();
            let _run = DurableRun::start(Arc::new(committer.crashed()), 0, &roots)
                .expect("the same graph recovers");
            let report = recovered
                .diff_against(&fresh, MAIN_BRANCH, &next, Phase::Planning)
                .expect("the finite input identifies its last position");
            assert_eq!(report.unreadable.len(), 1, "only count starts empty");
            assert_eq!(report.unreadable[0].missing, MissingRegion::Elements(n));
        }
        match sink_answer {
            Some(answer) => {
                let written = out.value().expect("the branch serves its sink");
                let [binding] = written.as_function().as_slice() else {
                    panic!("the program writes one value to `out`: {written:?}")
                };
                assert_eq!(format!("{:?}", binding.output), answer);
            }
            None => assert_eq!(print.counts(), (1, 1), "the branch answers `main`"),
        }
    }

    /// A `main` output counts its printer's durable answers and flushes the printer.
    #[test]
    fn a_main_output_answers_durability_as_its_printer_does() {
        let print = Arc::new(Printer::default());
        let output = MainOutput {
            print: print.clone(),
            terminal: AtomicBool::new(false),
            finished: AtomicBool::new(false),
        };
        let tile = Tile::Scalar(crate::interpreter::ColumnValue::Ints(vec![1]));
        output.process(&tile).expect("the printer takes the answer");
        assert_eq!(output.durable_through(), Some(0), "sent, not yet durable");
        output.flush().expect("the printer flushes");
        assert_eq!(output.durable_through(), Some(1), "durable after the flush");
    }

    /// A run whose printer takes the terminal answer and makes it durable finishes the branch.
    #[test]
    fn a_durable_terminal_answer_finishes_the_branch() {
        let (_ctx, mut live) = started();
        let print = Arc::new(Printer::default());
        let ended = live
            .run(1, &|_| print.clone(), &mut ToTheEnd)
            .unwrap_or_else(|refused| panic!("{refused}"));
        assert!(matches!(ended, Ended::Done(_)));
        assert_eq!(print.counts(), (1, 1), "one answer, made durable");
        assert!(live.poll_finished());
    }

    /// A run whose printer rejects the terminal answer, or rejects the flush that makes it
    /// durable, fails and leaves the branch unfinished.
    #[rstest::rstest]
    #[case::a_rejected_send(Printer { reject_terminal: true, ..Printer::default() })]
    #[case::a_failed_flush(Printer { reject_flush: true, ..Printer::default() })]
    fn a_failed_terminal_answer_leaves_the_branch_unfinished(#[case] print: Printer) {
        let (_ctx, mut live) = started();
        let print = Arc::new(print);
        assert!(
            live.run(1, &|_| print.clone(), &mut ToTheEnd).is_err(),
            "the run fails with the printer"
        );
        assert!(!live.poll_finished(), "the branch has no durable answer");
    }
}
