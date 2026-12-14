# Cambra Inspector — web frontend

The CodeMirror 6 frontend for the Cambra program inspector. It is a small
single-page app: on load it fetches `/api/snapshot` from the inspector server
(`src/inspector_server/`) and renders the program source alongside one IR tree
pane per pipeline pane, cross-linked across all panes via the pane provenance
graph. On a run with a control port the source pane is an editor that reloads
the running program ([Editing the program](#editing-the-program)).

## Principle: snapshot-first, all client-side

Every interaction is a **pure client-side lookup over the `/api/snapshot`
payload the client already loaded** — zero round-trips, works offline. The
frontend calls exactly one endpoint (`/api/snapshot`) and never talks to the
backend again; hover types, goto-definition, squiggles, and source↔tree
highlighting are all computed from indices derived from that one payload.

> **Ship-everything-once is an M1 decision, not a permanent one.** It is correct
> *because M1 is static* — the whole model (source + typed IR + source map) is
> cheap, immutable, and computed once at compile time. The post-M1 live surface
> **cannot** ship everything: runtime values are `O(N·K·T)` and recomputed on
> demand, so they move to per-query/streaming over the CQRS transport. The
> `Store` here builds all indices eagerly in its constructor from one payload;
> adding live values is **not** a matter of adding a field — it will require
> reworking the store into an incremental/streaming model. That is an expected,
> additive migration (the static read model is a true subset of the live one),
> but flagged here so the eager-load architecture is understood as scoped to M1.

## Running the inspector

See [Running it](../docs/inspector.md#running-it). No `cargo`? After `npm run build`,
`npm run dev` proxies `/api` to a running inspector — see [Build](#build).

## Interactions

| Action | Result |
|---|---|
| **Hover** an identifier or expression in the source | Tooltip with the tightest enclosing IR node's `label`, its type(s), and `provenance`. A monomorphized definition shows the *set* of specialized types (e.g. `Int \| String`). On a use-site, the tooltip also offers a **"→ jump to definition"** link. |
| **Left-click** a term in the source | Selects the tightest enclosing IR node — highlights it in the source and reveals + highlights it in the IR tree (expanding ancestors). The source → tree cross-link. |
| **Drag** across source text | Selects every node the range covers, and traces all of them through every pane at once. A click is the same gesture with an empty range, so there is no modifier to learn. The range is left exactly where the reader put it — an edge cutting a node still pulls that node in, and the difference shows as blue-versus-amber rather than by moving the selection. |
| **Ctrl/Cmd-click** a variable use in the source | Goto-definition: jumps + scrolls to the def-site and selects its node in both panels. The IDE/LSP-standard gesture (Ctrl, or ⌘ on macOS); the hover-tooltip link does the same thing for discoverability. |
| **Click** a node row in the IR tree | Selects the node — highlights its source span in the editor and scrolls to it. The tree → source cross-link. |
| **Click the ▸ / ▾ twisty** on a tree row | Expands / collapses that subtree (distinct from selecting the row). |
| **Read** the source | Syntax highlighting from the VS Code grammar, in the classes the VS Code and Neovim grammars use ([editors/README.md](../editors/README.md#inspector)). `./ci.sh editors` checks it against the lexer over every `.cambra` file in the repository. |
| **Edit** the source, on a run with `--control` | The pane is editable. While its text differs from the version running, it is *edited*: hover, goto-definition and selection are off, the strip under the editor says so, and the other panes keep describing the running version. `Tab`/`⇧Tab` (or `Mod-]`/`Mod-[`) move the selected lines by two spaces, `Enter` keeps the line's indentation, and `Mod-z` undoes. |
| **Mod-Enter** in an edited source pane | Reloads `main` with the pane's text. Accepted, the panes redraw on the new version and the strip reports how many operators it kept. Refused, the errors are underlined where they are and the running version keeps running. See [Editing the program](#editing-the-program). |
| **Hover a squiggle** in the source | The diagnostic message. Type errors underline the offending span — and still render even when the program fails to compile, since the source panel always loads. |
| **Open the ☰ Panes menu** in the header | A checkbox per pane. Unchecking one hides it and widens the rest; the hidden set persists across reloads. Every pane is listed, Source included — the invariant is that the layout is never empty, so the last visible pane's checkbox is disabled rather than Source being pinned. Panes cannot be reordered. |
| **Drag the divider** between two panes | Moves width between those two panes and no other; double-click resets them, and a focused divider moves 16px per arrow key, stopping a pane at 20px rather than closing it. A pane dragged under 20px is tinted, and closes on release as if unchecked in the Panes menu; checking it again restores the width it had before the drag. Widths persist across reloads. |
| **Toggle Graph below** in the header | Pressed (the default), the operator graph takes the full width under a row of the other panes, with its detail panel at its right end and its key under both. The graph is as tall as its drawing and key, and at least 260px; the row takes the rest of the screen, and at least half of it. Neither is taller than a screen less a pane's title bar, and the page scrolls when the two are taller than the screen. Released, the graph goes back in the row at its own position, and the page fits the window. The choice persists across reloads. |
| **Drag the divider** under the row of panes, with the graph below | Sets the row's height; the page grows or shrinks and the graph keeps its height. The row stops at 20px rather than closing, and at a screen less a pane's title bar. Double-click returns it to the screen the graph leaves, a focused divider moves 16px per arrow key, and the height persists across reloads. |
| **Scroll** with the pointer on the strip down the right edge, or on the header | Scrolls the page. Over a pane, the wheel scrolls that pane until its end. The strip and the header stay put while the page moves, so a pane never slides under the pointer and takes the scroll over. A selection scrolls the panes that show it and never the page. |
| **Click a pane's Copy button** | Copies that pane's text to the clipboard. The source pane yields the program verbatim; a tree pane yields one indented line per row; the Diagnostics pane yields each card's three lines. The button reports the outcome — a refused write says so rather than looking like it worked. |

The header shows the program name, the snapshot kind (`post-inference`, or
`failed` when the program has errors), and a values badge that follows the live
run: `waiting for values`, `live · frame N`, `finished`, or `disconnected`. A
payload no run produced (`meta.version` 0, as under `--inspect-only`) reads
**static (no values)**.

Cross-linking is bidirectional: **left-click** a source term to find its IR
node, **click** an IR row to find its source span, and **Ctrl/Cmd-click** (or
the hover-tooltip link) on a use to jump to its definition. (Right-click is left
to the browser — hijacking it would also remove copy/inspect and is unreliable.)

## Toolchain

- **Vite** (build + dev server)
- **TypeScript** (strict)
- **CodeMirror 6** (`codemirror`, `@codemirror/state`, `@codemirror/view`,
  `@codemirror/language`, `@lezer/highlight`) for the read-only source editor
- **vscode-textmate** — the tokenizer VS Code runs, which runs the VS Code
  grammar in the source pane (`src/cambraSyntax.ts`). It takes the grammar's
  regular expressions as JavaScript `RegExp`s, so Oniguruma's WebAssembly stays
  out of the bundle
  ([editors/README.md](../editors/README.md#inspector)).
- **`vite-plugin-singlefile`** — inlines all JS and CSS into one
  `dist/index.html` with zero external requests (no CDN, no external fonts), so
  the page is offline-capable and embeddable.
- **elkjs** — the layered layout the operator pane draws with. It is
  EPL-2.0 / GPL-3.0-or-later against this repository's Apache-2.0.
  `src/graph/layout.ts` states the contract with no reference to it and
  `OperatorView` takes a `GraphLayout` rather than constructing one, so
  `src/graph/elk.ts` is imported once outside that directory, where `main.ts`
  mounts the pane; `src/graph/NOTICE` records why that keeps the EPL out of the
  rest of the code. `dist/index.html` ships elkjs in object form, so
  `vite.config.ts` copies the repository's `NOTICE` and the EPL-2.0 text into it
  as a leading comment.

The IR tree is plain DOM (not a CodeMirror instance); only the source editor is
CodeMirror. The operator pane is plain DOM too: absolutely positioned nodes over
one SVG sheet of edges, so a node inherits the same tokens every other pane uses
and can hold live content.

## Build

```bash
npm install
npm run build      # tsc --noEmit, then vite build -> dist/index.html
npm run typecheck  # tsc --noEmit only
npm run test       # vitest run; its setup dumps every gallery program through `cargo test`
npm run dev        # local Vite dev server (proxy /api to a running inspector)
```

`npm run build` emits a single self-contained `dist/index.html`.

## Tests

The correctness-critical pure functions are unit-tested with **vitest** (run in
CI via `./ci.sh web`). Vitest's setup first dumps every gallery program's payload
through `cargo test` (`src/__fixtures__/dumps.ts`), so a run needs `cargo`, and the
first one builds the Rust test suite unless that build is already in place:

- `offsets.test.ts` — the byte↔char bridge, round-trips on multi-byte (`café`,
  `×`) and astral (emoji surrogate-pair) input.
- `indices.test.ts` — `tightestNodeAt` (nested → innermost; coincident spans →
  deepest), `typesAt` (narrowest-span type set, deduped, read from the node's
  `type` field), and `definitionAt`.
- `links.test.ts` — the cross-pane resolver: identity adjacency (both
  directions), mono fan-out edges (1→N, transitive to sibling clones),
  source-span projection/dedup, and graceful degradation on unknown seeds.
- `store.test.ts` — over gallery programs' payloads: the B5 hole→type stitch, cross-pane
  resolution, and the wire-shape contract (including `meta.schema === 1`).
- `sourceView.test.ts` — the pure gesture logic `hoverPayloadAt` (label / type
  set / provenance / goto-def name) and `resolveSourceClick` (plain vs.
  Ctrl/Cmd-click goto-def), which the CodeMirror handlers call directly.
- `main.test.ts` — the byte-based `byteLineStarts`/`lineCol`/`formatSpan`
  arithmetic, `serializeDiagnostics` (the Diagnostics pane's copy text, asserted
  against the same `diagnosticLines` the pane renders from), and a jsdom
  degraded-render test over `type_error`'s payload.
- `treeView.test.ts` — `resolvedTypeTooltip`, and `serializeTree`: the copy
  grammar row by row, the two-space indent, the omitted refinement-predicate
  subtrees, and a fixture case pinning one line per rendered node.
- `clipboard.test.ts` — `copyToClipboard`'s three outcomes: an absent API, a
  successful write, and a refused one.
- `dom.test.ts` — how far a pane scrolls for each alignment, and that
  `scrollWithin` moves the scroller it is given and no other.
- `paneVisibility.test.ts` — the never-empty floor, hidden-ids ordering,
  subscriber notification, and the persistence edges: a stale id, a corrupt
  value, and a storage that throws on read or on write.
- `paneMenu.dom.test.ts` — open/close, `aria-expanded`, the disabled last box,
  a scripted toggle that the floor still refuses, and re-sync on an external
  change.
- `wireValidate.test.ts` — `validateSnapshot` accepts every real fixture and
  throws (naming the path) on malformed payloads; this is the runtime
  replacement for the old unchecked `as Snapshot` cast.
- `cambraSyntax.test.ts` — the source pane's highlighting: every grammar regex
  compiles as a `RegExp`, the scanner's match order, the scope-to-class rule, a
  mounted editor colouring each class and re-colouring an edit, and a
  `style.css` rule for every Vim group.

`scripts/check-highlight.ts` is not a vitest test. It needs the lexer's spans,
which `cargo run -p chl-parser --example dump_tokens` prints, so
`./ci.sh editors` runs it under `vite-node`
([Editor highlight check](../editors/README.md#editor-highlight-check)).

`offsets.ts` and `indices.ts` are slated for a Rust port (see below), so their
tests double as the behavioural spec for that port.

## Committed bundle (R7)

`dist/index.html` is **committed to the repo on purpose**. The server embeds it
via `include_str!` (see `src/inspector_server/serve.rs` in the `cambra` crate),
so a plain `cargo build` produces a working inspector **without requiring
Node**. The
`.gitignore` here keeps `node_modules/` and Vite caches out of the tree but
explicitly tracks `dist/index.html`. After changing anything under `src/`, rerun
`npm run build` and commit the regenerated bundle. The bundle also embeds
`editors/vscode/syntaxes/cambra.tmLanguage.json` and
`editors/highlight-classes.json`, so a change to either needs the rebuild too.

## Module layout

The frontend is vanilla TypeScript (no framework), split into small modules:

- `offsets.ts` — the **byte↔char bridge** (correctness-critical, see below),
  and what a byte offset names in the source: a span's text and its line.
- `dom.ts` — element construction, and `scrollWithin`, which scrolls a pane to
  what it shows. `Element.scrollIntoView` also scrolls the page, so no pane
  calls it; the source pane's editor takes the same rule through a CodeMirror
  scroll handler.
- `indices.ts` — derived lookups over **one pane's** node table: `nodeById`
  (the table, keyed) / `depthById` and `predicateIds` (walked from `root`
  through the child edges), and the spatial queries `tightestNodeAt`, `typesAt`,
  `definitionAt`. Built once per pane.
- `links.ts` — the **cross-pane resolver** (correctness-critical, unit-tested):
  `buildLinkGraph` keys the dense `paneLinks` edges by adjacent pair;
  `resolveLinks` walks them bidirectionally/transitively from a seed set to
  per-pane highlight sets + source spans.
- `store.ts` — a tiny reactive layer holding the snapshot + per-pane indices +
  the link graph + a shared, cross-pane `selection`. It resolves each selection
  to a per-pane highlight set; that resolved state **is** the cross-pane link.
- `sourceView.ts` — the CodeMirror editor plus hover/goto-def/squiggles and the
  resolved source-span highlight (primary vs. linked).
- `cambraSyntax.ts` — the source pane's syntax highlighting: the VS Code
  grammar under `vscode-textmate`, each token's scope mapped to its class in
  `editors/highlight-classes.json`, as a CodeMirror `StreamLanguage`.
- `treeView.ts` — one collapsible IR tree pane, parameterized by `paneId`,
  rendered by walking the pane's node table from `root`, cross-linked to every
  other pane.
- `operatorView.ts` — the operator pane, drawing the subscription graph left to
  right. Nodes are boxes of the lines `graph/box.ts` decides, edges run producer
  to consumer, and the feedback edges are withheld from the layout and bowed out
  below as back edges. An edge enters its consumer at a port of its own, in the
  order the consumer holds its inputs, and carries its role where the consumer
  draws two or more inputs. Edges curve between layers in one ink and differ by
  dash: solid for an owned input (`value`), dashed for one several consumers may
  reach (`share`), dotted for a back edge. A key under the graph explains each
  operator family, kind of edge and mark the graph draws, and the two
  highlights; it folds to its title, and the fold persists across reloads.
- `operatorDetail.ts` — the panel at the operator graph's right end, or under it
  when the graph is in the row of panes, for the operator
  selected in that pane: its full tiling, its source line, its inputs and
  consumers by role, and the rows the live frame last carried for it. The frame
  carries every probed operator, so the panel needs no pin; it draws the rows
  with the Values pane's `liveLinesOf` and `lineElement`.
- `graph/model.ts` — what that pane draws, derived from the wire. A
  `FanOutSlot` and a single-consumer `Constant` are suppressed, the first onto
  the edge that replaced it and the second into the operator that reads it.
  Every suppressed id stays addressable: `viewItem` answers which element draws
  it, because a pane link may name any node on the wire.
- `graph/family.ts` — an operator's family, the square in its box's header,
  from a table keyed by the operator's kind. A kind the table does not list is
  `other`, and the key names it.
- `graph/box.ts` — what one box holds, line by line, and the size those lines
  take: the operator's family square, kind and id, its tiling wrapped at the
  180px cap and never cut, and a line per constant it reads, prefixed by the
  input the constant fills and cut at the box's edge. The layout places boxes
  before any is drawn, so the pane draws exactly these lines and no line may
  wrap in CSS. Its `BOX` holds every size a box is drawn at: the pane writes
  each as a `--layout-*` custom property, which `style.css` draws with, and
  marks a drawn box that cuts a line short with `data-overflow` and a console
  warning.
- `graph/layout.ts`, `graph/elk.ts` — the layout contract and its one
  implementation, kept apart so replacing the engine replaces one module. A
  layout that rejects leaves the pane listing its operators in wire order
  rather than blank, so every id stays selectable.
- `clipboard.ts` — the one impure clipboard call, isolated so the serializers
  that feed it stay DOM-free and directly testable.
- `paneVisibility.ts` — which panes the layout shows, and the `localStorage`
  round-trip. DOM-free, and deliberately not in the store: `Store`'s one
  listener carries a `Resolved`, which is the resolution of a *selection*.
- `paneSizes.ts` — each pane's share of the row, as a weight, and the drag that
  moves length between two neighbours. DOM-free. A hidden pane keeps its weight;
  one a drag closed lends it to the neighbour, which returns it when the pane is
  shown again.
- `splitters.ts` — the dividers, which measure the two panes beside them at the
  press, coalesce moves into one paint per frame, and hand a pane dragged shut
  to `PaneVisibility`. Its drag gesture is shared with the divider under the
  row of panes.
- `paneLayout.ts` — where the panes go: one row, or the wide panes (the operator
  graph) full width under a row of the rest. Both layouts are one DOM of a top
  and a bottom region, so switching moves the wide panels and rebuilds no view.
  With the graph below, the graph's region is as tall as its drawing, and the
  row takes the screen it leaves unless the divider under the row sets the
  row's height. The page scrolls when the two are taller than the screen, and a
  gutter down the right edge takes the wheel for the page. It owns the splits in
  each region and applies `PaneVisibility` to the panels, the regions and the
  dividers.
- `paneMenu.ts` — the header's checkbox dropdown. It reads `PaneVisibility`
  rather than caching it, so an external change reaches the boxes.
- `reload.ts` — reloading from the source pane: whether the server takes a
  reload, the `POST /api/reload` transport, and the `EditSession` that holds a
  reload's outcome and the reader's edit across the redraw a reload causes.
- `main.ts` — fetch `/api/snapshot`, build the store, render the source pane +
  one tree pane per pane entry.

### The byte↔char bridge (`offsets.ts`)

Cambra `Span`s carry **UTF-8 byte offsets**; CodeMirror positions are document
offsets in **UTF-16 code units**. They coincide for ASCII but diverge on any
multi-byte character, so **every** crossing between a Cambra span and a CM
position routes through `OffsetMap.byteToChar` / `charToByte`. The map is built
once per source (cumulative byte length per code-point boundary) and queried by
binary search.

## Editing the program

`GET /api/capabilities` answers `{"reload": true}` on a run started with `--inspect --control`.
The page then holds one `EditSession` (`reload.ts`) for its lifetime, and the source pane is
editable. `Mod-Enter` posts the pane's text to `POST /api/reload`, which reloads `main` through the
run's control port (`src/inspector_server/reload.rs`). The panes redraw on the new version the way
they follow any reload of `main` (`followReloads`).

- **Edited.** The payload's spans are bytes of the compiled text. While the document differs from
  it, the pane switches hover, goto-definition and selection off, paints no span, and clears the
  shared selection on entering the state. Undoing back to the compiled text switches them on again.
- **A refused version** comes back with the compiler's diagnostics as byte spans into the text
  sent. The pane converts them against that text, clamps them to the document, and underlines
  them. A refusal with no span, such as removing a variable the running state holds, is reported
  in the strip.
- **The redraw carries the editor.** A disposed source pane leaves its caret, its focus and, when
  it was edited, its text on the session, and the next pane takes them. So the reader's own reload
  lands with the caret where it was, and a reload from elsewhere (another tab, the control port)
  leaves text the reader has not sent in place, still edited, over the new version. The undo
  history does not survive the redraw.
- **One reload at a time.** A `Mod-Enter` while one is in flight does nothing.
- **A finished program takes no reload.** On the frame marked `final` the session finishes, the
  pane turns read-only and the strip says why. The server answers a reload sent after that with
  409 ([program-evolution.md](../src/ccl/design/program-evolution.md#reload)).

There is no compile-from-scratch: the control port has no verb that restarts `main` with nothing
kept.

## Scope: multi-pane (interactive, snapshot-first)

The view is a **generic, N-pane layout**: a source pane plus one pane per
pipeline pane, ordered upstream → downstream — `[source]` then one pane per
pipeline pane in order, each `flex: 1 1 0` (equal width). The panes come from the
payload's `panes[]`; adding a pane is a backend payload change, not a frontend
rewrite. The layout is one pane wider than the wire's pane list, the extra one
being the source pane, which is what the header's pane filter exists to narrow.

`describePanes` (`main.ts`) names that pane set once — source, then the pipeline
panes, or a single diagnostics pane on a degraded snapshot — and both the layout
and the filter menu iterate it. Hiding a pane is `display: none`; the view stays
mounted, because tearing one down would leak its store subscription, lose every
expand/collapse in a tree, and come back blank (the views react to selection
*changes*, and `setSelection` early-returns on an equal one).

- **Source pane** — CodeMirror editor, read-only unless the server takes a
  reload ([Editing the program](#editing-the-program)), with:
  - **hover tooltips**: hovered position → tightest enclosing IR node → its
    `label`, type set (joined with ` | `), and `provenance`. Anchored on the
    **post-inference** pane (the one carrying resolved types).
  - **goto-definition** on **Ctrl/Cmd-click** a use-site (or the hover-tooltip
    link): selects the def-site as a source selection so every pane follows.
  - **diagnostic squiggles** — gutter markers + hover messages mapped from
    `diagnostics[]`, set on the view with `@codemirror/lint`'s `setDiagnostics`
    as it mounts. The document is read-only and the diagnostics are fixed, so
    nothing re-lints. **These render in the degraded snapshot too** (no panes
    but diagnostics present), so a type-error program still underlines its
    error.
  - **selection highlight**: three roles, three hues, because they are three
    different claims and one hue at three alphas cannot be told apart:
    - the **caret** (`--caret`, ember) is where the reader clicked. It needs
      `drawSelection()`: CodeMirror draws no caret in non-editable content, so
      before that nothing showed the click position at all.
    - **`.cm-sel-node`** (`--sel-here`, blue) is what the reader *pointed at*
      and nothing more — the token under a click, the dragged range, or the
      span of a row clicked in a pane (`Resolved.pointedAt`). Deliberately not
      a node's extent: clicking `if` resolves to the statement it opens, and
      painting that strongly made a click anywhere inside a block look the
      same.
    - **`.cm-link-node`** (`--sel-elsewhere`, amber) is every span the
      resolution reached. On the `if` above that is the rest of the statement
      *and* the `with begin():` line above it, which the downstream panes
      attribute to the same construct.

    `flattenHighlights` partitions the spans before they become decorations, so
    no offset carries two marks and a colour means its role rather than however
    many spans landed there. The tree panes carry the same two roles in the same
    two colours: blue for the nodes that *are* the selection — the anchor and
    its images — and amber for every node the links reached. Every pane paints a
    role as a tint and a line of its hue (`--sel-here-line`,
    `--sel-elsewhere-line`): under a source span, down a tree row's left edge,
    and around a graph box or constant; a glyph fills with it. A selected box
    also takes a ring. A pane can hold no anchor at all (`ExprStmt` is rewritten
    away by channelize, so a statement has no counterpart downstream) and says
    so with a `no-anchor-notice` line rather than leaving a pane of amber to
    read as a fault. There is no active-line highlight: CodeMirror's stock one
    rendered its own base-theme colour next to the span mark, so two similar
    blues marked different things.
  - **range selection**: the editor's own selection is the gesture. An
    `updateListener` on `selectionSet` turns `state.selection.main` into a
    `{ kind: "source", from, to }` store selection, so a drag needs no mouse
    handling and shift+arrow works for free.
- **IR panes** — one collapsible tree per pane (label, type, node id, edge
  labels), **cross-linked across all panes**: clicking a row selects that node
  in its pane; the store resolves it through the **pane link graph** to a
  highlight set in *every* pane (primary vs. linked) plus the source spans. A
  pre-inference pane (holes/untyped) carries a **"pre-inference (holes)"** badge
  in its header. On a degraded/`failed` snapshot a diagnostics list replaces the
  trees.
- **Header**: program name, `payloadKind`, and a values badge driven by the
  `LiveStore`'s status (`valuesBadge` in `main.ts`); `attachLive` sets that
  status to `not-run` for a payload with `meta.version` 0.

### Cross-pane links are the dense `paneLinks` (bidirectional, transitive)

The adjacency between two consecutive panes is the backend's **dense**
`paneLinks` map: every edge, self-edges included. A node reaches the same NodeId
in a neighbouring pane through the shipped `[id, id]` self-edge, so the client
follows edges only and has no identity special case; a monomorphization or inline
fan-out is the `u !== d` edges. `links.ts` resolves a click to the full
provenance chain by walking this graph **both directions, transitively** — so
clicking one mono clone in the post-inference pane lights up its pre-inference
original *and* every sibling clone (the type-set) (`buildLinkGraph` /
`resolveLinks`, unit-tested in `links.test.ts`).

### `tightestNodeAt` is a TS prototype of the D4 policy

`tightestNodeAt` implements the **D4 tightest-enclosing** policy (smallest
containing extent; ties — coincident spans, e.g. the `def` case or
monomorphized clones — broken by greatest IR depth). It is deliberately
prototyped in TypeScript here; a **Rust port** is a tracked followup, and the
backend answers no positional query, so this is the only implementation of the
policy. Until then, `indices.test.ts` pins the behaviour as the port's spec.

**Not yet implemented** (F3):

- Scope/locals panel — the payload carries no scope table, and adding one means
  a channel naming a binder site (`src/inspector_model/design.md`, "What the
  model cannot say"). Outline/symbol panel, a "show internals"
  (synthetic/derived nodes) toggle, syntax highlighting, theming polish.
