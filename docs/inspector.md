# The Cambra program inspector

A web view of a compiled Cambra program: the source alongside one IR tree pane
per retained compiler pane, cross-linked by true node→node provenance. On a run
with a control port, the source pane also edits the program and reloads it. It is served by the `cambra` binary itself — `cambra --inspect-only
<program>` — and this directory holds the CodeMirror frontend it embeds and
serves.

> **Milestone 1 — static, no values.** The inspector shows the *program*, not an
> execution: types and structure, no runtime values or ticks. Its one mutation
> endpoint, `POST /api/reload`, exists only under `--control` and hands the
> version to the control port.

## What it shows

- **Source pane** — the CHL source in an editor, with syntax highlighting,
  hover types, Ctrl/Cmd-click goto-definition, and diagnostic squiggles. It is
  read-only unless the run has a control port; then `Mod-Enter` reloads `main`
  with the edited text ([web/README.md](../web/README.md#editing-the-program)). The highlighting is the VS Code grammar run in the page, and
  `./ci.sh editors` checks it against the lexer beside the VS Code and Neovim
  grammars ([editors/README.md](../editors/README.md#inspector)).
- **Values pane** — the rows the operators a reader pinned currently hold, over
  the `/api/live` websocket. Pinning is a gesture in the source rather than a
  selection, so the pane keeps showing a construct while the reader reads
  elsewhere. A line per producer, because one operator builds one per `FanOut`
  branch.
- **Operator pane** — the dataflow graph the program runs, drawn left to right, full width under the
  other panes and as tall as its drawing and key, at least 260px. The row of panes takes the rest of
  the screen, and at least half of it, unless the divider under the row sets the row's height.
  Neither is taller than a screen less a pane's title bar. When the two are taller than the screen,
  the page scrolls, from the header or the strip down its right edge. The header's **Graph below**
  button puts the graph back in the row of panes, and the choice persists. A box holds a square for
  the operator's family, the operator's kind and id, its tiling wrapped to the box's width, and a
  line per constant it reads, named by the input the constant fills. An edge enters its consumer at
  a port of its own, in the order the consumer holds its inputs, and carries its role (`input`,
  `fn`, `0`) where the consumer has two or more. A key under the graph explains its families, edges,
  marks and highlights, and folds to its title. Selecting an operator opens a panel beside the
  graph, or under it in the row of panes, with its full tiling, the source it came from, its inputs
  and consumers, and, under `--inspect`, the rows it last produced. Without `--probe`, probing runs
  only while a page is connected, so a program that finishes before the page loads shows no rows.
- **IR panes** — one collapsible tree per pipeline pane, ordered
  upstream → downstream: **pre-inference**, **post-inference**,
  **post-channelize**, **post-lambda-elim** and
  **post-planning**. The set is the compiler's `PANES` table, not a list the
  inspector keeps.
- **Cross-pane links** — clicking in any pane highlights the corresponding
  node(s) in every other pane and the source span(s) they trace to, following
  the retained per-phase provenance shipped dense (self-edges included, so a
  monomorphization fan-out is just the non-self edges). Pre-inference holes
  (`_`/`?N`) show their resolved downstream type on hover.
- **Refinement predicates** — a predicate riding a type slot is a node like any
  other, reaching the frontend as a child edge marked `predicate: true` rather
  than a positional one, so it links across panes the same way the value tree
  does. One predicate term shared by several type slots is one entry of the
  pane's node table that several edges name. The tree panes draw no row for one:
  the node's rendered `type` already shows the predicate, and the interiors
  outnumber the program (arithmetic's post-planning pane is 121 predicate rows
  to 11 of program). They stay on the wire because their ids are endpoints of
  the pane links.

See [`web/README.md`](../web/README.md) for the full interaction table and the
frontend's design.

## Architecture

Compile once at startup, serve a static snapshot; every interaction is then a
pure client-side lookup over that one payload (no per-request recompilation, no
round-trips).

Both halves of the server live in the `cambra` crate, because the thing being
inspected is the compiler:

- The **read-only model** — the payload shape and the span/name indices it is
  built from — is `src/inspector_model/`. It answers no positional query: every
  lookup is the frontend's, over the shipped tables.
- The **transport and delivery vehicle** is `src/inspector_server/`: it turns
  the model into JSON (`snapshot_json`), serves it over HTTP (`serve.rs`), and
  embeds the built frontend bundle. `wire_check.rs` is the structural validator
  both those tests and `tests/it/inspector_wire.rs` assert the wire against.

```
browser ──HTTP──> cambra --inspect-only ──> inspector_server ──> inspector_model ──> compile_program
        GET / + /api/snapshot            tiny_http + serde_json    read-only model
```

## Directory contents

| Path | What it is |
|---|---|
| `web/` | The CodeMirror 6 / TypeScript frontend. **Has its own [README](../web/README.md)** — build, tests, module layout, and the byte↔char bridge. |
| `web/dist/index.html` | The built, self-contained single-file bundle, committed and `include_str!`-embedded by the server (so `cargo build` needs no Node). |
| `web/src/__fixtures__/` | The frontend tests' helpers, and their setup (`dumps.ts`), which dumps every gallery program's payload before they run. |

The programs are the demo gallery's (`tests/programs/`, tabulated in
[docs/demo-programs.md](../docs/demo-programs.md)) — the inspector has no
example corpus of its own.

## Running it

From the repo root:

```bash
cargo run -- tests/programs/polymorphic/program.cambra --inspect-only        # serves on :8080
cargo run -- program.cambra --inspect-only=9000                              # custom port
```

Then open <http://localhost:8080> — the server binds loopback only.

Routes: `GET /` (the frontend), `GET /api/snapshot` (the full model — degrades
gracefully to source + diagnostics on a compile failure), `GET /api/diagnostics`,
`GET /api/live` (a websocket carrying a run's recorded values),
`GET /api/capabilities` (`{"reload": bool}`), and `POST /api/reload` (reload
`main` with `{"source": …}`, under `--control` only).

`--inspect-only` compiles the program and does not run it, so `/api/live`
completes its handshake and carries nothing. `--inspect` runs the program, and
while at least one client holds `/api/live` open it records the values each
operator returns and publishes a probe frame after each pull that carried rows.
With no client connected nothing is recorded, and a run costs what it does
without `--inspect`
([design.md](../src/inspector_model/design.md#probing-follows-the-live-route)).
`--inspect --probe` records from the program's start whether or not a client is
connected, so a page opened after a short program has finished still shows what
flowed through each operator. The two modes are exclusive, and both serve the
same panes.

A probe frame's shape is defined by `ProbeFrame` in
[`frame.rs`](../src/inspector_model/frame.rs), and pinned by
`wire_check::assert_probe_frame_shape` and the fixture
[`probe_frame.json`](../web/src/__fixtures__/probe_frame.json).

With `--control` as well, the panes follow the version `main` runs: after a
`/reload` of `main` the page fetches the new payload and redraws, keeping each
pin whose construct the new version still has. Another branch is not shown. See
[design.md](../src/inspector_model/design.md#a-reload-of-main-is-followed).

Under `--control` the source pane is editable, and `Mod-Enter` posts its text to
`POST /api/reload`. The route sends the version to the main loop as the control
port's own `/reload` of `main`, so the two are one operation, and the page
follows the result as above. It admits only a JSON `POST` whose `Host` names
loopback and whose `Origin`, when present, is the page's own
([`reload.rs`](../src/inspector_server/reload.rs)). A posted version is one file,
as on the control port.

### One-shot snapshot dump

`--dump-snapshot` prints the `/api/snapshot` JSON to stdout and exits, **without
starting the (never-exiting) server**:

```bash
cargo run -q -- tests/programs/list_min/program.cambra --dump-snapshot
```

The frontend's tests read this dump of every gallery program. Their setup writes the dumps through
`write_gallery_snapshots` in `tests/it/inspector_wire.rs` before any test runs.

## Testing

**Backend (Rust):** `cargo test -p cambra` — the model and provenance substrate
(`src/inspector_model/`), the JSON shape and server bodies
(`src/inspector_server/`), and the wire over fresh dumps of the gallery programs
(`tests/it/inspector_wire.rs`).

**Frontend (TypeScript):** see [`web/README.md`](../web/README.md). In short, from
`web/`: `npm run typecheck`, `npm run test` (vitest), `npm run build`. The source
pane's highlighting is checked against the lexer by `./ci.sh editors`
([Editor highlight check](../editors/README.md#editor-highlight-check)).

> ⚠ **Never run `npm run dev`** — it starts a Vite server that does not exit.
> All of `typecheck` / `test` / `build` are one-shot. `--inspect-only` also
> blocks forever; for scripted inspection use `--dump-snapshot` instead.

## Editing the frontend

`web/dist/index.html` is committed on purpose and embedded at compile time, so
the binary works without Node. **After changing anything under `web/src/`, rerun
`npm run build` and commit the regenerated bundle** — `ci.sh web` compares it
against a fresh build (see the "Committed bundle (R7)" section of
[`web/README.md`](../web/README.md)). The bundle also embeds
`editors/vscode/syntaxes/cambra.tmLanguage.json` and
`editors/highlight-classes.json`, so a change to either needs the rebuild too.

## Design & background

Design rationale, decisions, and the implementation plan live in the **design
vault** (a separate repository), under the `program-inspector` project — e.g.
`multi-pane-inspector.md` (the N-stage view + provenance chain), <!-- doc-refs-ignore: vault doc -->
`provenance-substrate.md` (stable IDs + side-table provenance), <!-- doc-refs-ignore: vault doc -->
`m1-static-plan.md`, and `api-surface.md`. The as-built provenance description <!-- doc-refs-ignore: vault docs -->
also lives next to the core code at `src/ccl/design/provenance.md`.
