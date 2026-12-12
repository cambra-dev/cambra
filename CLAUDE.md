# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

For architecture and design context, see [docs/design.md](docs/design.md).

## Build Commands

```bash
cargo fmt        # Run formatter
cargo build      # Build the project
cargo clippy --all-targets -- -D warnings            # Lint (debug) — fast inner-loop check, NOT the full gate
cargo clippy --release --all-targets -- -D warnings  # Lint (release) — CI runs this too; catches debug-only (cfg(debug_assertions)) breakage the debug pass misses
./ci.sh fast     # Inner-loop gate: fmt + debug clippy (lib/bins) + tests over every workspace member, plus the frontend's typecheck and vitest. Skips the release clippy pass, doc, shellcheck, doc-refs, formal, the editor grammars, and the vendored-bundle freshness check. ~1/3 the time of the full gate — use this while iterating.
./ci.sh formal   # The Lean model (formal/): `lake build` — which elaborates every theorem and evaluates every #guard — then the differential oracles. Skips loudly with no `lake` on PATH; fails instead under CI.
./ci.sh compiler_scaling  # Release compiler peak RSS budgets; see tools/compiler-scaling/README.md.
./ci.sh editors  # The editor grammars (`editors/`) against the lexer: the TextMate grammar under Node, the Vim syntax file under headless Neovim, and the inspector's source-pane highlighting (`web/src/cambraSyntax.ts`) under Node, over every `.cambra` file, each editor's indentation against `editors/indent-cases.json`, and the language server through Neovim's client. Skips loudly per editor with no `node` or `nvim` on PATH; fails instead under CI. Part of the full gate, not of `fast`.
./ci.sh vscode   # The language server through VS Code's client and the extension in `editors/vscode/`, in a headless VS Code that the first run downloads (about 1 GB). Runs in CI's `editors` job, not in the local full gate. Pins the VS Code version (`CAMBRA_VSCODE_VERSION`, default in `ci_vscode`).
./ci.sh guide    # The guide (`guide/`) through the build its pages load: the compiler as WebAssembly (`guide/wasm/build.sh`), every chapter played through it under Node with recorded solver answers and again with Z3 for WebAssembly (the site's `z3-solver` package), then the site's typecheck, tests and build. `cargo test guide` plays the same chapters natively and is part of the suite. Not part of the full gate. Skips loudly with no `node` or no `wasm32-unknown-unknown` target; fails instead under CI.
./ci.sh --fix    # Authoritative gate: fmt + all four clippy passes + doc + formal + tests + the frontend, auto-formatting first. Run when asked; GitHub CI runs the same gates on every push.
cargo test -q --no-fail-fast      # Run all tests
cargo test <name>  # Run a specific test by name
cargo it <name>    # Run the tests matching <name> in cambra's library test build (unit tests and tests/it/), with the executable they spawn
```

`cargo test --lib` builds no `cambra` executable. The tests that run the command line spawn
`target/<profile>/cambra` (`tests/it/cli.rs`), so under `--lib` they find the executable an
earlier build of that profile left, and fail when there is none or when a source it compiles from
changed since. Adding `--test cli` builds it: `cargo it <name>` (`.cargo/config.toml`) is
`cargo test -p cambra --lib --test cli <name>`.

The local default is `./ci.sh fast` (or a bare `cargo test <name>`), including before pushing. Run the full `./ci.sh` when asked.

GitHub's `test` job runs `./ci.sh test` with debug assertions on, and `test_no_assertions` runs
the suite with them off. Both build at `opt-level=1` with `lto = "off"`, as every local build does:
`[profile.dev]` in `Cargo.toml` sets both, and the test profiles inherit them. A debug test build
checks the provenance gate on every compile. Both jobs set `CAMBRA_REFINEMENT_ORDER=random:<seed>`
from the commit, so each draws a refinement order per compiled program; on a failure, `ci.sh`
reruns each failing test forward and reversed and reports which order it fails in.

CI lints in **four configurations**, because each one compiles code the others do not. Passing the plain debug `cargo clippy` is **not** sufficient; the full `./ci.sh` and GitHub CI run all four.

| Pass | What only it compiles |
|---|---|
| `ci_clippy` | debug, all targets — the baseline |
| `ci_clippy_release` | release: `#[cfg(debug_assertions)]`-gated items referenced by ungated code |
| `ci_clippy_oracle` | the library with `test-helpers` on, and the differential oracle that requires it: `--all-targets` leaves out the oracle (`test = false`), and nothing else turns the feature on |
| `ci_clippy_wasm` | the library for `wasm32-unknown-unknown`: every `cfg(target_arch = "wasm32")` item, which no native pass compiles. Skips loudly with no such target installed; fails instead under CI |

The pattern is the same in each case: a configuration that nothing compiles is a configuration that rots, and the failure is silent rather than loud — a default-off feature hides a gated impl from every pass that leaves it off.

### Debug symbols

The `dev` profile builds with `debug = "line-tables-only"`. Backtraces, `perf`, and breakpoints on
a function or a `file.rs:line` work. A debugger (gdb, lldb, VS Code's CodeLLDB) shows no variables,
arguments, or types: `info args` answers `No symbol table info available`.

For a debugging session, build with full debug info:

```bash
CARGO_PROFILE_DEV_DEBUG=full cargo test --no-run   # or cargo build / cargo run
gdb target/debug/deps/<test-binary>-<hash>
```

The setting changes every crate's compile flags, so the first build with it and the first build
after it rebuild the workspace into the same `target/debug`. To keep full debug info on, export
`CARGO_PROFILE_DEV_DEBUG=full` in the shell, or put `[profile.dev]` with `debug = "full"` in
`~/.cargo/config.toml`, which applies it to every Cargo project for that user. A launch
configuration that builds through Cargo (CodeLLDB's `"cargo"` key) takes the same variable in its
`env`. Do not set it in a committed file: `target/` sizes grow about 2.4× (`Cargo.toml`, the
comment on `[profile.dev]`).

The `no-assertions` profile builds with `debug = false`; nothing debugs that tree.

## General Instructions

### When in Doubt, Ask

Stop and ask before proceeding when:

- A task is ambiguous and you could reasonably interpret it multiple ways
- Something in the code contradicts what you'd expect from the design docs or CLAUDE.md
- You're about to make a non-trivial architectural choice that isn't covered by existing patterns
- A test fails in a way that suggests the premise of the task may be wrong
- You're unsure whether a change should be made in the interpreter, lowering, or both

Prefer a short clarifying question over a best-guess implementation. Getting it wrong wastes more time than pausing to confirm.

### How to think about changes to this codebase

Cambra is a language and database substrate, not product code. Two things follow:

**The substrate quality compounds.** In a language/type-system/database every piece interacts with every other piece, so complexity multiplies rather than adds. Tradeoffs that are fine in product code (a small special case here, a bit of duplication there) compound non-linearly here. Default toward simpler primitives even when the local diff is slightly larger.

**Abstractions are first-class deliverables.** Your task is to make Cambra better, not just to complete the current session's instructions. Cambra is a deliberately-constructed framework of abstractions; introducing well-justified ones is often the work itself, not something to avoid. An abstraction is justified if it either (a) makes a concept that is currently implicit in the code or semantics *explicit*, or (b) collapses a recurring shape that is already being duplicated. It is **not** justified by "this would be cleaner" or "we might need this later" — the signal has to come from the existing code or the existing semantics, not from aesthetics or speculation.

Specific decision points where this matters:

- **Adding a special case.** Before adding `if foo == X { ... } else { normal path }` or its equivalent, pause and ask whether the existing abstraction is wrong — whether `X` is revealing internal structure of the type/operation/concept that hasn't been named yet. The special case is sometimes right; the bar is "I noticed and decided," not "I noticed and didn't think about it."

- **Recurring shapes.** When the same structural pattern appears across what should be unrelated constructs, flag it — even if you are not going to refactor it as part of the current task. A comment, a note in the PR, or a question to the user is what keeps the signal from being lost. Silently leaving it for the third or fourth duplication is how complexity compounds.

- **New concepts threaded through layers.** When a task requires adding a new concept or special case across several layers (parse → lower → type-check → eval, say), stop and ask whether the concept is real or whether you are papering over a missing distinction. Threading something widely is expensive and hard to undo; a clarifying question first is usually worth it.

- **Bug fixes that reveal structural problems.** If a bug is a symptom of a structural confusion (a missing distinction, a wrong abstraction, a leaky boundary), the surface fix paves over it. If the structural fix is too big to fold into the current task, flag it as a separate change — neither silently widen the scope nor silently ignore it.

- **Defensive checks at internal boundaries.** Add `debug_assert!`, `unreachable!`, and explicit invariant checks at pass boundaries and between modules where load-bearing assumptions live. Don't go overboard — assertions that just restate what the type system already enforces are noise. Add them where the invariant is real but not type-enforced: pass output shapes, module-boundary preconditions, post-conditions on internal helpers. Name what the invariant *is* in the assertion message.

- **Guard algebra is exact.** A guard operation or restatement names exactly its region; where the representation has no spelling for one, fail loudly and flag the gap rather than answering a smaller guard ("releasing less is sound" is false). See `src/interpreter/design-operators.md`, "Guard operations are exact".

### Prose style: specifications, not blog posts

Design docs, code and doc comments, PR descriptions, commit messages, and answers in chat are
specification prose. The reader arrives to look one thing up and already knows they need it, so lead
with the claim and stop. Blog-post habits cost that reader time on every visit: building to a point,
keeping the reader company, admiring the design.

- **The conclusion is the first sentence.** No scene-setting, no reveal, no "it turns out".
- **Cut sentences that only announce another sentence.** "There are two problems here." "Let's look
  at how this works."
- **State what the code does, in the present tense.** No tour, no `we`, no second person.
- **No hedges, intensifiers, or significance claims.** A claim needing a hedge needs a bound
  instead: "at most one", not "usually only one" — a vague quantifier is an unwritten invariant.
- **No stress italics.** Italicizing `is` or `not` puts a speaking voice in the text; name the
  contrast in words instead.
- **A design doc records a decision rather than arguing for it.** Prose answering an objection
  nobody raised is argument; state the invariant instead.
- **One claim per sentence, with the claim in the main clause.** Content stacked into em-dash asides
  makes the reader reassemble it from fragments; asides are for genuine parentheticals. Keep a
  necessary condition with its claim rather than splitting it into an unconditional statement.
- **Use linear sentence structure.** Keep each clause's subject and predicate together. Do not
  interrupt them with another clause or a long aside, or nest relative clauses inside one another.
  Move restrictions into an initial condition, a separate sentence, or a short modifier. Preserve
  every actor, quantifier, exception, and causal relationship. Do not replace clauses with opaque
  noun stacks or split already-clear sentences merely to make them shorter.
  Add `that` when it clarifies a relative-clause boundary; do not add it mechanically to short,
  unambiguous phrases. An explicit relative pronoun does not repair a delayed main predicate.
- **One name per concept.** If the codebase already names the concept, use that name rather than
  coining a second name or substituting a synonym to avoid repetition. If it has no name, describe
  the mechanism.
  A coined term spreads into other files, and then into identifiers, before anything defines it.
  Report existing coined vocabulary in the session before deciding whether to change it. Convert
  the affected passage within the change's scope, and leave the rest to the author.
- **Every claim is checkable.** Name the code, test, or doc heading that makes it so, or label the
  conjecture.

Length follows from these rules rather than being a separate target. The
[prose skill](.claude/skills/spec-prose/SKILL.md#imitate-these-not-the-nearest-paragraph) selects
exemplar passages; it does not endorse every sentence in those documents. Take facts from the
surrounding reference material, not sentence shape. Convert older-style prose within the affected
passage rather than matching it.

None of this is mechanically checkable, and a word-level gate would report dash counts as if they
were quality. Before writing or revising a doc section or a comment, load the `spec-prose` skill
(`.claude/skills/spec-prose/SKILL.md`): it carries the before/after pairs, the voice failures, and
the read-back list. `.claude/hooks/prose-check.py` points at that skill when an Edit or Write adds
prose, once per file per session, and judges nothing.

### Hard-wrap Markdown at 100 columns

Prose in a `.md` file wraps at 100 columns. A soft-wrapped paragraph is one long line, so editing a
clause rewrites the whole paragraph in the diff and a review comment can only attach to all of it.

Wrap the prose and leave the structure alone: headings, tables, fenced code, YAML frontmatter, and
link targets stay on one line, because a wrap changes what several of them mean. Commit messages and
PR descriptions are the exception — GitHub renders a wrap inside a paragraph as a ragged line break,
so they stay soft-wrapped (`.claude/skills/pr-description/SKILL.md`).

### Code Comments

Comment when the *why* is non-obvious — a hidden constraint, a load-bearing invariant, an unusual choice, behavior that would surprise a reader. Skip comments when a good name and a clear signature already convey the intent. Follow rustdoc best practices for public items; don't manufacture docstrings to hit a coverage target.

Avoid comments that describe the history of the codebase.  Comments should explain how and why the code works.  If there is an alternative approach that seems reasonable but doesn't work, it's ok to describe that, but the comments should always fully make sense just by looking at the current version of the code.

### Embedded source in tests: use `indoc!`, never `\n`

A test's CHL (or any embedded source) program must read as the program it is. Write
multi-line programs with `indoc! {r#"…"#}` (already used in
`tests/it/compilation_pipeline/transactions.rs` and `tests/it/chl_parser_roundtrip.rs`),
**never** as a single string with embedded `\n`: escaped newlines hide the
indentation an off-side-rule language depends on, and a one-line diff on such a case
touches the whole program.

Two corollaries:

- **A genuinely one-line program stays a plain string.** `indoc!` is for programs
  with line structure, not a uniform wrapper.
- **Don't let boilerplate force `indoc!` on a one-liner.** If cases share a fixed
  trailing line (a program value, a call that makes something live), append it in
  the test body and let each case carry only its own content.

### Referencing docs and sections

Cross-references into the docs are checked by `./ci.sh doc_refs` (Markdown
links/anchors between docs, and `<name>.md` citations in Rust comments *and* doc
prose) and a broken one fails CI. Two rules keep references from rotting:

**Use a checkable form.**

- *Doc → doc*: a Markdown link — `[text](path.md#anchor)`. The `#anchor` is
  validated against the target's headings. This is the preferred form in a doc:
  it survives the same renames a quoted title does, and the anchor is checked too.
- *Code → doc*: the doc path followed by the section's **exact heading text** in
  double quotes, adjacent — e.g. ``see `src/ccl/design/ir.md`, "Application
  shape"``. The checker confirms the quoted title is a real heading. Prefer this
  over an anchor fragment in code: a title survives section reordering and reads
  as prose. (Details and the citation grammar: `.github/scripts/doc-refs/README.md`.)

Either form must name a **heading**, spelled **exactly**. A bold paragraph
lead-in is not citable (no anchor, nothing to check) — promote it to a heading in
the same change if you need to point at it. An abbreviated title (`"The model"`
for *The model: histories and causal recursion*) reads fine and fails the check;
that gap is where silent rot lives. A quoted title in doc prose is checked
wherever it sits, including hanging off a link — both halves of `[mutability.md](mutability.md), "The model"` are validated. <!-- doc-refs-ignore: illustrative -->

**Never reference something uncheckable — it rots silently because nothing can
validate it.** Specifically avoid:

- *Section numbers across docs* (`§4.6`) — cite the heading (anchor link or
  quoted title) instead. (Existing `§`-refs are being migrated to links as a
  follow-up; don't add new ones.) A `§` *followed by a quoted title* is now
  checked on the title, but the number in front of it still isn't — drop it.
- *Transient identifiers*, which are wrong almost immediately: PR-stack positions
  ("the PR above/below", "PR 3 in the stack"), PR/issue numbers used as if they
  were stable section markers, review-comment numbers, and dated notes ("the
  2026-06-29 notes"). If the thing you want to point at is durable, give it a
  heading and cite that; if it isn't, inline the substance instead of pointing.

When you rename a heading, `./ci.sh doc_refs` flags every inbound link and
citation, from code and from docs — update them in the same change.

### Rendering CCL ASTs in conversation

When showing a CCL AST in chat or when writing code comments — walking through an example, illustrating what a pass sees, comparing before/after a rewrite — **render it in symbolic form** (the output shape of `ccl::symbolic::symbolic` / `symbolic_typed`). The whole reasoning surface here is the algebra; symbolic notation makes that legible at a glance.

Vocabulary, matching `src/ccl/symbolic.rs`:

- **Apply**: `arg ▷ func` (left-assoc; `a ▷ f ▷ g` means `(a ▷ f) ▷ g`).
- **Apply with `Proj` as function**: postfix dot-access. `t ▷ .0` → `t.0`, `rec ▷ .name` → `rec.name`.
- **Compose**: `f ≫ g ≫ h`.
- **Arguments**: `args(a, b)` passes an explicit parameter list; `args()` passes none.
- **Lambda**: `λ x → body`. A list of parameters: `λ (x, y) → body`, and `λ () → body` for none. With annotated param: `λ x : T → body`. With refinement: `λ x : {T | predicate} → body` (an unresolved refined base renders by its own type form: `{_ | predicate}` for a `Hole`, `{?N | predicate}` for an `Infer`). The refinement rides the param *type* — there is no separate lambda refinement slot — and the predicate appears bare inside the braces; do not write `{T | Refined(p)}`.
- **Let**: `let x = e in body`.
- **LetType** (a type alias declaration, removed by `uniquify`): `let type Name = T` then `in body` on the next line, mirroring `Let`'s layout.
- **Run** (a `run` statement before linking, which linking replaces with the run's chain): `run name = module` then `in body` on the next line.
- **Abstract** (a value known only by its type, a module's parameter until a run binds it or while the module is checked on its own): `abstract`.
- **MutDecl** (a mutable variable introduction — the `:=` operator's *declaring* half, the only node that binds a mutable variable): `x : Mut(V, D) := init` then `in body` on the next line, mirroring `Let`'s layout. The type suffix is omitted when the binder type is a bare `_`/`?N`, so a pre-inference introduction renders `x : Mut(_, _) := init`. Erased by the mutability-elimination phases, which turn it and its `MutWrite`s into a `LetRec` recurrence or a chain of shadowing `Let`s.
- **Comprehension** (the surface comprehension node, which `crate::ccl::comprehension` lowers to the `cast`/`λ`/`▷` encoding between `mut_read` and inference): `[element for x in xs if p]` — the element, then each generator followed by its guards, matching CHL's own spelling: `[e for x in xs if p for y in ys]`.
- **Raise / Try** (exception elimination replaces both right after inlining): `raise 𝑒`, and `try { body } except 𝑇 as 𝑒 → handler; …` with each clause in source order.
- **Aggregate**: `Sum(input)`, `Max(input)`, etc. — the kind name then parens.
- **LetRec** (causal mutually-recursive group): `letrec b₁ = e₁; …; bₙ = eₙ in body` (bindings separated by `;`) — what the mutability-elimination phases (`mut_elim` for overwrite, `channelize` for append) emit before loop planning.
- **Transact** (the domain-parameterized recurrence carrier `plan_loops` produces from a `LetRec`): `transact (k₁ = init₁, …) { [reads]⇒[writes] over source do body; … }` — the store keys with their seeds, then one writer per site (its read/write footprint, iteration source, and decision body). A **nested** `Transact` — an inner loop's recurrence, run once per position of the loop around it — renders `transact under 𝑃 (k₁ = init₁, …) { … }`, where `𝑃` is the writers' parameter: every component is a morphism of it rather than a closed value, so the seeds and the source read differently from a top-level `Transact`'s. `Transact` is born by loop planning (`plan_loops`, in `planning/loops.rs`) *after* `lambda_elim` (its writer bodies are already point-free); op-conversion dispatches on the domain: a concrete iteration extent → the `InductionStore` changelog, `Txn` → the commit operator. `Transact` is the only recurrence carrier — every loop and every transaction renders as one.
- **Literals**: `1`, `true`/`false`, `"str"`, `unit`.
- **Binops**: standard infix with precedence parens (`a + b`, `x == y`, `p and q`, etc.).
- **Unary**: `-x`, `not x`.
- **Tuples / lists**: `(a, b)`, `[a, b, c]`.
- **Records**: a record **value** renders with parens + colons — `(name: a, age: b)` (the renderer emits `(field: val, …)`, `src/ccl/symbolic.rs`); a record **type** renders with braces + colons — `{name: T, age: U}` (`Display for Type`, `src/ccl/mod.rs`). Braces are for types only; do not render a record value with braces.
- **List mappings** (in lowered list literals): `[0 ↦ e0, 1 ↦ e1]`.
- **Variant construction / destructuring**: `` `tag(payload) `` — a backtick introduces an arm, in a term as in a type. **Arm names are lowercase**: an arm is a constructor (a term), and `Caps` in CHL means a type. A `match` arm destructures with the same form: ``match d { `commit(w) → w + 1 ; `abort(a) → 0 }``. The payload is always written in a *term*, including the nullary constructor's (`` `abort(unit) ``), because the `Unit`-valued expression sitting there is a real node — unlike an arm's type, where "stores nothing" is the whole content.
- **Variant project / wrap** (the point-free eliminator and constructor `lambda_elim` mints): ``variant_project(`commit)``, ``variant_wrap(`commit)`` — the tag keeps its backtick inside the builtin.

Types (from `Display for Type` in `src/ccl/mod.rs`):

- **Function**: `(T ⇒ U)` for a compute function; `(T ⤇ U)` (plain-text `|=>`) for a data function (the domain is the data map, joins must be lossless). Lowering picks the kind from the CHL construct (see `src/ccl/design/type-inference.md`, "4.6 Data vs compute functions"); only a function parameter, a freshened scheme, or the funkind hole of an annotation `_ |=> V` (a fresh variable per occurrence) carries a `FunKind::Var`, pinned by the value that reaches it. `Display` renders it live: a data collection shows `⤇`, a compute function (and an unpinned kind var) `⇒`. A comprehension over a **let-bound** collection source resolves to `⤇` just like one over a literal source (`let x = [1,2,3] in [y + 10 for y in x]` is `⤇`) — its domain is a data collection.
- **Sigma**: a value whose type is a dependent sum. `Display for Type` writes the binder — `Σ (σ : K). body` — and so should you; see the Σ entry under *Symbolic notation for types and terms* below. A witness reference renders `σ`, bound or free alike; binder ids are off by default and `CCL_SHOW_BINDERS=1` turns them on (`σ@n`, `Σ (σ@n : K). body`) for the case that is about identity. A listing kind renders as its candidates in brackets (`[Int@1, Int@2]`), a described kind by name (`UIntRanges`, `Type`).
- **Refinement**: `{T | predicate}` — predicate is rendered via `symbolic`. A **singleton** (a base refined by exactly `__elem == <lit>`) renders `T@lit`: `{Int | __elem == 7}` is `Int@7`.
- **Element reference** (in a predicate, `Display for Name`): `__elem` is the element of the refinement whose predicate holds it, and `__elem^𝑛` the element of the refinement `𝑛` refinements further out. A type inside a predicate reads that predicate's element as `__elem^1`: `{𝐼 | __elem ▷ xs ▷ 𝑓 == __elem^1}`. See `src/ccl/design/type-inference.md`, "A refinement's element is referenced by index".
- **UIntRange**: `0..n`, with the upper endpoint excluded; `0..0` when empty.
- **Hole**: `_`.
- **Infer**: `?N` (where `N` is the variable id).
- **DataSource**: `source(name)`.
- **Variant** (a tagged sum): ``{`arm1{T1} | `arm2{T2}}`` — braces around the arms, each arm introduced by a backtick with its stored type in braces. An arm that stores nothing is written bare (``{`commit{Int} | `abort}``, not `` `abort{Unit} ``), and a payload that is itself brace-delimited reuses those braces rather than doubling them (``{`pair{a: Int, b: Int}}``). A single-arm sum is just the general form with one arm: ``{`none}``, ``{`some{Int}}``.
- **Union** (an *anonymous positional* sum, what `++` produces — not a tagged variant): `T1 | T2`. Its `Index` keys carry no user-meaningful information, so it renders as a flat join with no arm tags. A channel fed from several sites is a `Copair` tagged by its sites, so its domain renders as a variant: ``{`out<<{Txn} | `out<<#1{Txn}}`` (`src/ccl/design/sites.md`, "Channel tags").
- **Dependent tuple**: `(i : A) × (j : B(i)) × C(i, j)` — `Type::DepTuple`, a telescope whose component reads the components before it by name; born after inference (see `src/ccl/design/type-inference.md`, "4.8 Dependent tuples"). One whose components read no earlier one is the plain tuple `(A, B)`, and a component that is itself a dependent tuple renders in parentheses.
- **Feed**: `Feed(T)` — a transient deferred-output type inference threads and `channelize` erases.
- **Mut**: `Mut(value, domain)` — a transient mutable-variable type inference threads and the mutability-elimination phases (`mut_elim`) erase; the domain is an induction extent or `Txn`. Its `HistoryKind` is `Overwrite` (the last-write-wins merge law); the append-law sibling is `Feed`'s `Append` kind.
- **Txn**: `Txn(R)` — the commit domain of the histories of realm `R`'s cells; the default realm's
  (`std::txn::Default`) renders `Txn`.

Do **not** write `Apply { function: ..., argument: ... }`, `Apply(f, x)`, `Compose([f, g])`, or other constructor-style forms — those are AST node names, not the rendering. Do **not** fall back to source syntax when the point is what the *AST* looks like. Only deviate if explicitly asked (e.g. "show me the Debug form", "give me the source").

When the type matters to the point being made (e.g. showing a domain refinement that triggers operator dispatch), include type annotations via `symbolic_typed`-style suffixes: `expr:type`.

### Metavariable notation in design docs

When design-doc prose and inline pseudo-code mix CCL syntax with meta-theoretic placeholders (stand-ins for any specific term, type, or predicate), italicize the placeholders using Unicode mathematical italic characters. Single-letter Latin: `𝑎`–`𝑧` (U+1D44E–U+1D467, lowercase, for term/value metas) and `𝐴`–`𝑍` (U+1D434–U+1D44D, uppercase, for type metas). One gotcha — italic lowercase `ℎ` lives at the legacy codepoint U+210E, not in the contiguous range. Digit subscripts: `₀`–`₉` (U+2080–U+2089) for indexed variants (`𝐷₁`, `𝐶₂`). Multi-character placeholders (`body`, `arg`, `param`, `predicate`, ...) and concrete identifiers (`xs`, `__gb_k`, `key_fn`, ...) stay upright. The convention applies to inline pseudo-code in backticks and to prose mentions, **not** to fenced code blocks — those represent literal source and stay in regular characters throughout. String literals (`"x"`, `"k"`) are also literal, not metavariables, and stay upright. Stars/underscores for italics don't work inside backticks; the Unicode math characters are pre-rendered italic glyphs that render correctly in any modern Markdown viewer.

### Symbolic notation for types and terms

Use the symbolic forms below in prose and inline pseudo-code (not in fenced code blocks, which represent literal source):

- **Function type with a whole-input binder** (`Type::Fun` with `binder: FunBinder::Whole(_)`):
  `(𝑥: 𝐴) ⇒ 𝐵`. `𝑥` is bound in `𝐵`.
- **Function type with no binder** (`Type::Fun` with `binder: FunBinder::None`): `𝐴 ⇒ 𝐵`.
- **Data function type** (`FunKind::Data`, rendered live): `𝐴 ⤇ 𝐵`, named-binder form `(𝑥: 𝐴) ⤇ 𝐵` — same associativity as `⇒`; the bar reads "the domain is the data".
- **Σ type**: **always write the binder, and kind it with `:`.** `Σ (𝐷 : [𝐷₀, 𝐷₁]). 𝐷 ⤇ 𝑉` — a sum is a data arrow carrying its binders, so the body is always the arrow, and every binder scopes over the domain. A described witness kind goes in the same position by name: `Σ (𝐷 : UIntRanges). 𝐷 ⤇ 𝑇`. A listing kind is written in **brackets** — `[𝑇₀, 𝑇₁]`, or `[𝑇₀, …]` where the length is beside the point — because braces are the record type's and a listing whose only cardinality marker is an `ᵢ` subscript (`{𝑇ᵢ}`) does not say whether it is one candidate or many. Reserve `∈` for membership of a candidate in a kind (`𝑑 ∈ 𝐾`, in a rule premise), not for the binder. Do **not** use an anonymous shorthand (`Σ[𝐷₀, 𝐷₁] ⤇ 𝑉`) or a lattice-operator spelling (`⨆[𝑇ᵢ]`) — the binder is what makes the scoping readable.
- **Refinement type**: `{𝑥: 𝑇 | 𝑝(𝑥)}` — standard subset-type notation.
- **Lambda** (term): `λ 𝑥 → body`, and `λ (𝑥, 𝑦) → body` over a list of parameters. The `→` after the binder separates the parameters from the body.
- **Forward apply** (term level): `𝑎 ▷ 𝑓` means `𝑓(𝑎)`.
- **Forward compose** (term level): `𝑓 ≫ 𝑔` means `λ 𝑥 → 𝑔(𝑓(𝑥))`.

Both `⇒` and `→` are right-associative. They are distinct: `⇒` is for *types*, `→` is for *terms* (lambda body separator and similar). Don't mix them.

Do not render type information as Rust struct syntax (e.g., `Fun { name: Some("k"), domain: K, codomain: ... }`) when prose calls for symbolic notation — the struct form is appropriate inside fenced ` ```rust ` blocks that show actual Rust source, but in symbolic positions use the arrow / refinement-bracket notation above.

### Workflow

After making code changes, run the formatter before running the code; prefer running the linter after ensuring the project builds. **Before creating or pushing a PR, run `./ci.sh fast` and confirm it is clean** (fmt + debug clippy + the frontend's typecheck and tests + the Rust suite, roughly a third of the full gate's time). Run the full `./ci.sh` only when asked. GitHub CI runs every gate on each push, including the parts `fast` skips: the release and lib-only clippy configurations, the doc build, the suite with `debug_assertions` off, the vendored-bundle freshness check in `ci_web`, and the `formal` gate (the Lean model plus its differential oracles). A green `fast` does not guarantee a green CI run; read the PR's checks after pushing.

When planning, include updates to the appropriate docs to reflect the changes; validate the docs are up to date before creating a PR. This includes `docs/design.md` and other `*/design-*.md` files close to source files that were changed.

### Keeping the cambra-coding skill current

`tests/programs/skill_examples.rs` runs every program in `.claude/skills/cambra-coding/examples/`
and fails when one stops compiling or answering as its header says. When a change breaks one,
update the example and its comments in the same change.

`tests/programs/skill_habits.rs` runs the rows of `references/python-habits.md` through the
`cambra` executable. `ROWS` holds each row's programs. A row that quotes a diagnostic has a program
that commits the habit, with text of the diagnostic that the row's last cell quotes. A row that
quotes none has a program in the CHL form the row gives, which writes its result to standard
output, with the lines it writes. The test fails when main rewords a quoted diagnostic
or starts accepting a habit, and names the row. Correct the row and its case in the same change.
A new row needs a case, or an entry in `UNCHECKED` with the reason.

Also update the skill when you:
- implement or drop a `[Planned]`/`[Decided]` CHL feature (`return`, `in`, `while`, recursion,
  `with t = begin()`, `@Discard`, structured HTTP requests) — `references/python-habits.md` lists
  each as missing, with its diagnostic;
- change the transaction read rule, the capability rules, or the reload refusals — the skill's
  "The model" and `references/reload.md` state them for authors, and the example comments quote
  inferred contracts.
- add, rename or remove a builtin, a std module or a library function (`SURFACE_BUILTINS` in
  `chl-parser/src/builtins.rs`, `stdlib/`, sources and sinks such as `std::http`) — the skill
  tells authors what exists, and `references/python-habits.md` lists what is missing;
- change the grammar, a keyword, or a lowering refusal's wording — the habits table quotes each
  diagnostic. `skill_habits.rs` catches the rows it has a case for; the prose in `SKILL.md` and
  `references/reload.md` goes stale silently.

The skill is user-facing: agents read it to write CHL, and its readers can't see the compiler's
source. When you change it:
- **State the language, not this compiler's defects.** A known compiler bug, a crash, a hang, a
  slow compile, or the shape that works around one does not go in the skill or its examples. Pin
  it with a test and fix the compiler: `#[should_panic]` on the failure, or `#[ignore]` where a
  run would abort the test binary or slow the suite. An example that hits one is replaced, not
  annotated.
- **Say what is missing plainly.** Name a feature that doesn't exist and what to write instead.
  Don't promise a `[Planned]` design or describe one as if it worked.
- **Check every claim against main.** Run each habit and copy its diagnostic verbatim from the
  output; don't paraphrase it or write it from the source. The example programs run under
  `tests/programs/skill_examples.rs`, and the habits table's rows under
  `tests/programs/skill_habits.rs`.
- **Keep answers in the skill.** A spec link backs a rule; it doesn't replace stating the rule. A
  pointer into compiler source or the tests serves a reader who has this repository, so state the
  answer first and give the pointer only as a fallback.
- **Keep it short.** Add a rule where an author would otherwise write the wrong program. Correct or
  delete a stale row; don't add a second row beside it.

`.claude/hooks/chl-skill-check.py` reminds an agent of these rules and the list above, once per
session, when an Edit or Write touches the CHL surface: `chl-parser/src/`, `stdlib/`,
`src/ccl/lower/` or `docs/chl-spec.md`.

### Compact instructions

When you are using compact, focus on test output and code changes.

### Git Conventions

- Do not attribute authorship to AI tools or models anywhere git records it — neither commit messages nor PR descriptions. This covers any form the attribution takes: `Co-Authored-By:` trailers, "Generated with"/"Created with" footers (e.g. `🤖 Generated with [Claude Code]`), tool/model names in the body, and any future variant. The rule is the intent (no AI authorship credit), not a fixed list of strings. PR descriptions matter because this repo squash-merges, so the PR body becomes the commit message on the main branch.
- When making changes, verify the freshness of the local repo by fetching and comparing the diff. The following commands do this, if there are differences, warn the user and ask the user whether they would like to pull or rebase.
   1. `git fetch origin`
   2. `git log main..origin/main --pretty=format:"%h%x09%an%x09%ad%x09%s"| head -n 20`
- Writing a PR title and description — or a commit description, which `gh pr create --fill` copies into the body verbatim — is the `pr-description` skill's job (`.claude/skills/pr-description/SKILL.md`): draft it cold in a subagent, an imperative title, summary first, then a review guide, sub-linear length, the Markdown mechanics, and the `gh api` workaround for editing a posted title and body. Load it rather than working from memory.

### Stack Management & Rebasing (jj)

`jj` (jujutsu, currently 0.44) is initialized over this repo's git checkout. Bookmarks are git
branches, so `git` and `gh` see every commit jj makes.

#### One stack, one workspace

```bash
jj workspace add ../cambra-<task> --name <task> -r main
cd ../cambra-<task>
```

Each workspace has its own working-copy commit, so concurrent tasks never share `@` or see each
other's edits, and each moves only the bookmarks it pushes.

The PR at the bottom of the stack:

```bash
# ... make the change ...
jj describe -m "Imperative subject line"
jj bookmark set dmills/<name> -r @
jj git push --named dmills/<name>=@
gh pr create --base main --head dmills/<name> --fill
```

Each PR above it repeats that from a new commit, based on the branch below:

```bash
jj new
# ... make the change ...
jj describe -m "Imperative subject line"
jj bookmark set dmills/<next> -r @
jj git push --named dmills/<next>=@
gh pr create --base dmills/<name> --head dmills/<next> --fill
```

`--named <name>=<rev>` registers a bookmark origin lacks; `--bookmark <name>` pushes one it already
has. 0.44 has no `--allow-new`. Branch names carry the `dmills/` prefix, applied by hand. A PR
stacked on a draft stays a draft: take the flag from the base rather than from this recipe.

**Before pushing:** run `./ci.sh fast` at the tip and confirm it passes; run the full `./ci.sh`
when asked. The release clippy pass is the gate `fast` skips that fails CI most often, so read the
PR's checks after pushing. Do not sweep a gate down the stack head by head; every PR gets its own CI
job, so pushing runs them all in parallel.

#### Following main

```bash
jj git fetch
jj rebase -s <stack-root-change-id> --onto main
jj git push -r 'main..@'
```

`-s` moves that commit and every descendant, bookmarks riding along, so one command moves the whole
stack. A lone PR is `jj rebase -b dmills/<name> --onto main`, where `-b` moves the commits reachable
from the bookmark but not from `main`. `-d` and `--destination` are aliases for `--onto`.

`-r 'main..@'` pushes every bookmark on the stack. `--tracked` pushes every tracked bookmark in the
repo, other workspaces' included, so it is the wrong tool here.

Conflicts are recorded in-commit and jj does not stop. Resolve bottom→tip: `jj edit <change-id>`
enters a commit, `jj resolve --list` lists its conflicts, and resolving a parent propagates down and
shrinks every descendant's. Each commit is a PR head, so each should build.

#### Reading the stack's shape

**A PR's base ref on GitHub is the stack's topology.** Any local record of it is a cache that goes
stale as main advances. Where the PRs belong to a GitHub stack object that base is GitHub-managed
and a direct edit is refused; see "GitHub-native stacks" below.

```bash
gh pr list --author @me --state open --json number,headRefName,baseRefName
```

#### Gotchas

- **Every command snapshots the working copy** and rewrites `@` unless given
  `--ignore-working-copy`. A bookmark sitting on `@` moves with the snapshot and exports to git, so
  a bare `jj status` can leave a branch on an empty commit while origin keeps the real one. Read
  with `jj log -r @ --ignore-working-copy`; recover with `jj bookmark set <name> -r <good-sha>
  --allow-backwards` then `jj abandon <empty-sha>`.
- **The op log is the undo.** `jj op log` records every operation and `jj op restore <op-id>`
  returns to one. A rebase never leaves the repo detached, so there is no `--abort`.
- **An edit lands in `@` as it is made.** There is no staging area, so the commit an edit belongs to
  is chosen before the edit rather than after: run `jj new` before starting a unit of work.
  `.claude/hooks/jj-published-commit.py` reports the case that rewrites published history — `@` at
  or below a pushed bookmark — and judges nothing else.
- **Conflicts propagate before they are resolved.** Every descendant of the first conflicted commit
  reports a conflict, most of it inherited. Fix the hunk once, at the lowest commit that owns it.
- **Required-field fallout is not a conflict.** A required struct field added low in a stack breaks
  construction sites in files with no textual conflict. These surface as compile errors; resolve
  them in the commit that introduced the field.
- **Stale editor diagnostics.** LSP and rustc diagnostics lag the working copy after `jj edit` hops
  between commits. Confirm with `jj status`, `grep`, or a real `cargo build`.
- **A git worktree is not a jj repo.** A jj command inside one fails with `There is no jj repo in
  "."`. Use a workspace.

### GitHub-native stacks

A **stack object** is GitHub-side state linking a chain of PRs, listed at
`GET /repos/OWNER/REPO/stacks` and reachable per-PR through GraphQL `pullRequest.stack`. It is
GitHub-side only: jj bookmarks and any local tracking know nothing about it. Chaining a PR's base
onto the branch below, as "One stack, one workspace" does, does not create one — `gh stack link`
does, and a PR outside a stack object keeps an editable base.

The stack object owns the base branches of its members. Everything below follows from that.

#### Creating and growing a stack

`gh stack link` takes branch names, PR numbers or PR URLs in stack order, bottom first, and keeps no
local tracking state; its help names jj among the tools it is meant to sit beside.

```bash
gh stack link dmills/<bottom> dmills/<next> dmills/<top>
gh stack link <stack-number> dmills/<new-top>    # append to an existing stack
```

It pushes each branch, reuses an open PR where one exists and opens one otherwise, and chains the
bases. `--base` sets what the bottom targets, and `--open` marks every PR ready for review, so pass
it only when that is intended. It never removes a PR from a stack, so it creates and grows but does
not reorder.

#### A stack locks its members' base branches

While a PR belongs to a stack, every base edit is refused:

```
PATCH /repos/OWNER/REPO/pulls/N  -f base=…
  422  Cannot change the base branch because the pull request is part of a stack.
```

Two ways that reads as something else:

- `gh pr edit <n> --base <branch>` fails with an unrelated *Projects (classic) is being deprecated*
  GraphQL warning, leaves the base unchanged, and never mentions stacks. Diagnose with
  `gh api -X PATCH` instead, and re-read the base afterwards rather than trusting either command.
- Closing the PR does not free it: `422 Cannot change the base branch of a closed pull request`.

#### Merging a member

A PR in a stack merges only through the asynchronous endpoint. `gh pr merge` fails with *This pull
request is part of a stack and must be merged using the asynchronous merge REST API*:

```bash
gh api -X PUT repos/OWNER/REPO/pulls/N/merge-async -f merge_method=squash -f merge_action=direct_merge
gh api repos/OWNER/REPO/pulls/N/merge-async/<uuid>   # status: pending, merged, enqueued or failed
```

The repo allows only squash merges; `merge_method=merge` fails as *Merge is not an allowed merge
method in this repository*. A draft must be marked ready first.

When a member merges, GitHub rebases every open member above it onto the new base and force-pushes
their branches, and the member just above takes the merged one's base. Every head above changes,
so `jj git fetch` before acting on any of them.

A merged PR stays in its stack: a PR cannot be un-merged, and nothing removes it.

#### Restructuring a stack

`gh stack unstack <stack-number>` dissolves the stack on GitHub. Its open members leave with
editable bases. Its closed members leave the stack, and their bases stay locked, because GitHub
refuses a base edit on any closed PR. It needs no TTY. A stack with no merged member is deleted
(`✓ Stack removed on GitHub (stack #N)`). A stack with a merged member keeps it, at its original
position, as a tombstone holding only merged PRs.

To reorder, unstack and then rebuild the stack through `init` and `submit`, which push the branches
and set every base in one step:

```bash
gh stack unstack <stack-number>
gh stack init <bottom> … <top>     # non-interactive; adopt the branches in the new order
gh stack submit --auto             # push branches AND set every base; creates a new stack
```

`submit` builds the stack from local tracking, and `init` is what records the new order there, so a
reorder needs it. Without it `submit` fails with *current branch "…" is not part of a stack*.
`unstack <stack-number>` also removes that stack's local tracking, so tracking left from a
`checkout` or an earlier `submit` does not survive to the `submit` after it. `init` refuses a branch
that is already tracked (*already part of a stack*). It may run before `unstack` only in a clone
that does not track the stack: tracking `init` records is not yet tied to a stack number, and the
unstack leaves it in place.

`init` reports `Found PRs for N of N branches` when each branch already has one, and `submit` prints
`Updated base branch for PR #N to <branch>` for exactly the bases that moved. `submit` leaves drafts
as drafts; `--open` marks every PR ready for review.

To drop members without reordering, unstack and then `link` the members that remain:

```bash
gh stack unstack <stack-number>
gh stack link <bottom-pr-url> … <top-pr-url>   # chains the bases; creates a new stack
```

`link` reports `Updated base branch for PR #N to <branch>` for each base it moves. Pass PR URLs
rather than branch names to keep it from pushing the branches.

Never run `submit` against a stack GitHub still holds. It pushes every branch first, then each
base update fails with `HTTP 422: Validation Failed … PullRequest.base is invalid`, printed as a
warning, and it exits 0. The heads have moved and the bases have not, so a reorder leaves a head
below its old base, and GitHub marks that PR merged (see the next section).

`gh stack modify` is the command the extension's docs point at for restructuring, but it is a TUI
whose only flags are `--abort` and `--continue`, so a script or an agent cannot drive it.

#### Never force-push a head to a commit at or below its base

Reordering puts some branch below one it used to sit above, which makes this the default failure of
hand-pushing a reorder. What GitHub does depends on how the head sits against the base, and only one
of the two is recoverable:

- **Head equal to the base commit** — the PR has no commits, GitHub closes it (`state: CLOSED`,
  `mergedAt: null`), and `gh pr reopen <n>` after repushing restores the body, draft state, base and
  reviews.
- **Head an ancestor of the base** — the base already contains it, so GitHub marks it
  `merged: true`. It is gone: `gh pr reopen` answers *can't be reopened because it was already
  merged*, and no API un-merges a PR. Nothing reaches `main`, the merge being bookkeeping, but the
  PR number and its description are lost.

So do not push branches by hand and then repair bases. Neither order is safe for a reorder: pushing
first can put a head below its old base, and linking first can point a base at a branch that still
contains the head. Run a reorder through `init` and `submit --auto`, which push and re-base in one
step ([Restructuring a stack](#restructuring-a-stack)). Dropping a member, as `settle_drafts.py`
does, is safe in either order, because no remaining head moves below another.

#### Operational notes

- `gh stack` needs a checked-out branch. On a detached HEAD it fails with *failed to get current
  branch: not on any branch*, so run it from a workspace or worktree.
- `gh stack checkout <PR>` writes local branches and switches to one. Run it in a scratch checkout,
  not in one holding work.
- Stack numbers and PR numbers do not overlap, so a bare number is unambiguous to `gh stack`.
- `GH_DEBUG=api gh stack <cmd>` prints the request and the real API error; the extension's own
  wording hides both.
- Membership, including merged members and their positions:

```bash
gh api graphql -f query='query { repository(owner:"OWNER", name:"REPO") {
  pullRequest(number:N) { stack { number size entries(first:20) { nodes {
    position pullRequest { number state merged headRefName baseRefName } } } } } } }'
```

### Parallel Workspaces

- **Create:** `jj workspace add ../cambra-<task> --name <task> -r main`
- **List:** `jj workspace list`
- **Remove:** `jj workspace forget <name>`, then delete the directory

All workspaces share one commit graph, so rebasing a commit from one workspace leaves another stale
when its working-copy commit descends from what moved. A workspace that reports staleness or blocks
commands is resynchronized with:

```bash
jj workspace update-stale
```
