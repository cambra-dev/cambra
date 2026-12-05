// Cambra program-inspector frontend — multi-pane (interactive, snapshot-first).
//
// On load it fetches `/api/snapshot` once and builds a `Store` (the source +
// per-pane indices + a shared, cross-pane selection). It then renders an
// N-pane layout:
//   - the program source in a CodeMirror 6 editor, with syntax highlighting,
//     hover types, Ctrl/Cmd-click goto-def, diagnostic squiggles, and the
//     resolved selection highlight (see sourceView.ts). It is read-only unless
//     the server takes a reload, and then the reader edits the program and
//     reloads `main` with it (reload.ts);
//   - one collapsible, cross-linked IR tree per tree-shaped pipeline pane
//     (treeView.ts), ordered upstream -> downstream;
//   - or — on a degraded/failed snapshot — a diagnostics list in place of the
//     trees. Squiggles still render in the editor in the degraded case.
//
// `describePanes` names that set once, and both the layout and the header's
// filter menu (paneMenu.ts) iterate it. A hidden pane keeps its view.
//
// Every interaction is a pure client-side lookup over the snapshot the client
// already loaded: zero round-trips, offline-capable. The shared selection in
// the store is the cross-pane link — a click anywhere resolves to a highlight
// set in every pane via the pane link graph (links.ts).

import "./style.css";
import { copyToClipboard } from "./clipboard";
import { renderPaneMenu } from "./paneMenu";
import { PaneSizes, loadPaneSizes, paneSizesKey, savePaneSizes } from "./paneSizes";
import {
  PaneVisibility,
  browserStorage,
  loadHiddenPanes,
  saveHiddenPanes,
} from "./paneVisibility";
import { Split } from "./splitters";
import { Store } from "./store";
import { SourceView } from "./sourceView";
import { ElkLayout } from "./graph/elk";
import { OperatorView, serializeOperatorGraph } from "./operatorView";
import { TreeView, serializeTree } from "./treeView";
import { type LiveStatus, type LiveTag, LiveStore, connectLive } from "./liveStore";
import { renderLiveMenu } from "./liveMenu";
import { LiveView, livePanelState, serializeLivePanel } from "./liveView";
import { validateSnapshot } from "./wireValidate";
import { EditSession, finishWithRun, postReload, serverReloads } from "./reload";
import { isIrPane } from "./types";
import type { Diagnostic, Snapshot, Span } from "./types";
import { el } from "./dom";

// Cambra `Span`s are UTF-8 *byte* offsets; for the diagnostics list we show
// ariadne-style `line:col` positions computed against the encoded byte stream.
/**
 * How an inspect gesture names itself: the construct and the line it sits on,
 * e.g. `Var(words): L8`.
 *
 * The construct rather than the operator, because that is what the reader
 * pointed at — one gesture becomes several operators, and naming it by any one
 * of them would name something they never chose.
 */
export function tagLabel(store: Store, nodeId: number, lineStarts: number[]): string {
  const anchorId = store.sourceAnchorPaneId;
  const node = anchorId ? store.indicesFor(anchorId)?.nodeById.get(nodeId) : undefined;
  const label = node?.label ?? `#${nodeId}`;
  const start = node?.spans[0]?.start;
  if (start === undefined) return label;
  // The line alone, not `line:col`: two gestures on one line are the same
  // construct often enough that a column would split one tag into several.
  let line = 0;
  for (let i = 0; i < lineStarts.length && (lineStarts[i] ?? 0) <= start; i++) line = i;
  return `${label}: L${line + 1}`;
}

/** The source bytes `[start, end)`, as text. Spans are byte offsets. */
function spanText(source: string, start: number, end: number): string {
  return new TextDecoder().decode(new TextEncoder().encode(source).slice(start, end));
}

/** A tag's construct in `store`'s payload: its span, and the text under it. */
export function tagSpan(store: Store, nodeId: number): LiveTag["span"] {
  const paneId = store.sourceAnchorPaneId;
  const span = paneId ? store.spanOf(paneId, nodeId) : null;
  if (span === null) return null;
  return {
    start: span.start,
    end: span.end,
    text: spanText(store.snapshot.source.text, span.start, span.end),
  };
}

/**
 * `tag`'s construct in a later version's payload, or `null` where it has none.
 *
 * Found by its span and the text under it, and confirmed by its label: the
 * anchor node with the same span, the same text and the same `label: Lline`
 * is the construct the reader pinned. An edit above it shifts its bytes and an
 * edit inside it changes its text, and either drops the tag rather than guess.
 */
export function resolveTag(store: Store, tag: LiveTag): Omit<LiveTag, "shown"> | null {
  const span = tag.span;
  const paneId = store.sourceAnchorPaneId;
  const index = paneId ? store.indicesFor(paneId) : undefined;
  if (span === null || index === undefined) return null;
  if (spanText(store.snapshot.source.text, span.start, span.end) !== span.text) return null;
  const lineStarts = byteLineStarts(store.snapshot.source.text);
  for (const nodeId of index.nodesInRange(span.start, span.end)) {
    const at = store.spanOf(paneId!, nodeId);
    if (at === null || at.start !== span.start || at.end !== span.end) continue;
    if (tagLabel(store, nodeId, lineStarts) !== tag.label) continue;
    const nodes = store.operatorsFor(nodeId);
    if (nodes.length === 0) continue;
    return { id: tag.id, label: tag.label, anchorId: nodeId, nodes, span };
  }
  return null;
}

export function byteLineStarts(text: string): number[] {
  const enc = new TextEncoder();
  const starts = [0];
  let byte = 0;
  for (const ch of text) {
    byte += enc.encode(ch).length;
    if (ch === "\n") starts.push(byte);
  }
  return starts;
}

export function lineCol(offset: number, starts: number[]): string {
  let line = 0;
  for (let i = 0; i < starts.length && starts[i] <= offset; i++) line = i;
  return `${line + 1}:${offset - starts[line] + 1}`;
}

export function formatSpan(span: Span | null, starts: number[]): string {
  return span ? `${lineCol(span.start, starts)}–${lineCol(span.end, starts)}` : "no span";
}

// What the Diagnostics pane shows when the compile failed without producing a
// diagnostic. Shared so the pane and its copy text cannot say different things.
const NO_DIAGNOSTICS = "No diagnostics, but the IR is unavailable.";

/**
 * One diagnostic's three rendered lines: heading, message, span. The renderer
 * and the copy serializer both read this, so a change to either reaches both.
 * The `bytes N..M` tooltip is not here — it is a hover affordance, not text the
 * pane displays.
 */
export function diagnosticLines(d: Diagnostic, lineStarts: number[]): [string, string, string] {
  return [d.severity, d.message, formatSpan(d.span, lineStarts)];
}

/** The Diagnostics pane as plain text: each card's lines, blank line between. */
export function serializeDiagnostics(diagnostics: Diagnostic[], lineStarts: number[]): string {
  if (diagnostics.length === 0) return NO_DIAGNOSTICS;
  return diagnostics.map((d) => diagnosticLines(d, lineStarts).join("\n")).join("\n\n");
}

export function renderDiagnostics(
  parent: HTMLElement,
  diagnostics: Diagnostic[],
  lineStarts: number[],
): void {
  const box = el("div", "diagnostics");
  if (diagnostics.length === 0) {
    box.appendChild(el("div", "empty", NO_DIAGNOSTICS));
    parent.appendChild(box);
    return;
  }
  for (const d of diagnostics) {
    const [head, message, span] = diagnosticLines(d, lineStarts);
    const card = el("div", `diag ${d.severity}`);
    card.appendChild(el("div", "diag-head", head));
    card.appendChild(el("div", "diag-msg", message));
    const loc = el("div", "diag-span", span);
    if (d.span) loc.title = `bytes ${d.span.start}..${d.span.end}`;
    card.appendChild(loc);
    box.appendChild(card);
  }
  parent.appendChild(box);
}

/** The header badge's text for a live run's status. */
function valuesBadge(status: LiveStatus): string {
  switch (status.kind) {
    case "connecting":
      return "waiting for values";
    case "not-run":
      return "static (no values)";
    case "live":
      return `live · frame ${status.published}`;
    case "finished":
      return "finished";
    case "lost":
      return "disconnected";
  }
}

function renderHeader(
  parent: HTMLElement,
  snap: Snapshot,
  panes: readonly PaneDescriptor[],
  visibility: PaneVisibility,
  disposers: (() => void)[],
  live?: LiveStore,
): void {
  const header = el("div", "header");
  header.appendChild(el("span", "title", "Cambra Inspector"));
  header.appendChild(el("span", "name", snap.source.name));

  const failed = snap.meta.payloadKind === "failed";
  header.appendChild(el("span", `badge${failed ? " failed" : ""}`, snap.meta.payloadKind));

  // Whether values are flowing, which is a different question from whether the
  // payload compiled. The badge follows the store's status, which `attachLive`
  // sets to `not-run` for a payload no run produced; with no store at all the
  // badge is static.
  const values = el("span", "badge", "static (no values)");
  header.appendChild(values);
  if (live) {
    const describe = () => {
      values.textContent = valuesBadge(live.get().status);
    };
    describe();
    disposers.push(live.subscribe(describe));
  }

  header.appendChild(el("span", "spacer"));
  renderPaneMenu(header, panes, visibility);
  parent.appendChild(header);
}

export interface PaneDescriptor {
  // Stable identity: "source", "diagnostics", or a stage id. Keys visibility
  // and its persisted set.
  id: string;
  // The pane's one name — its title bar and its row in the filter menu.
  label: string;
  badge?: string;
  // The `.panel` modifier class: "source" or "tree".
  paneClass: string;
  // The pane's plain-text rendering, produced on click rather than at render
  // time — serializing every tree on load would cost the whole IR for a button
  // most sessions never press.
  copyText: () => string;
  // Build the pane's view into its body, once. A view that cannot lay itself
  // out while its panel is `display: none` returns a callback to run whenever
  // the pane is revealed.
  mount: (body: HTMLElement) => (() => void) | void;
}

/**
 * Every pane the layout renders, in order: the source pane, then one per
 * pipeline stage — or, on a degraded snapshot, a single diagnostics pane. A
 * stage is drawn by `TreeView` or, for the operator graph, by `OperatorView`.
 *
 * Source is first and mounted first, and that ordering is load-bearing:
 * CodeMirror lays out against its panel's size, so the editor is built while
 * its panel is the only one in the row.
 */
export function describePanes(
  store: Store,
  live?: LiveStore,
  // Pin the operators a position reaches, and reveal the values pane so the
  // reader sees the result of the gesture they just made.
  onInspect?: (nodeId: number, operators: readonly number[]) => void,
  // Where a pane leaves the function that releases what outlives its DOM: a
  // `live` subscription, or the editor's `window` and `document` listeners. So a
  // redraw after a reload leaves nothing of the previous panes listening.
  disposers: (() => void)[] = [],
  // Present when the server takes a reload, which makes the source pane
  // editable (reload.ts).
  session?: EditSession,
): PaneDescriptor[] {
  const snap = store.snapshot;
  let source: SourceView | undefined;
  const panes: PaneDescriptor[] = [
    {
      id: "source",
      label: "Source",
      paneClass: "source",
      // The snapshot's text unless the reader has edited it. Not the editor's
      // document otherwise: `Text` normalizes line breaks on construction, so a
      // CRLF source would come back from CodeMirror with the CRs stripped.
      copyText: () =>
        source?.isEdited ? source.view.state.doc.toString() : snap.source.text,
      mount: (body) => {
        const view = new SourceView(body, store, onInspect, session);
        source = view;
        disposers.push(() => view.dispose());
        // A revealed editor has never measured against a real box, and it does
        // not reliably measure itself: CodeMirror's ResizeObserver path drops a
        // resize within 75ms of a docView update, and a selection made while
        // hidden leaves a scrollTarget that defeats its hidden-editor bailout.
        return () => view.view.requestMeasure();
      },
    },
  ];

  // A degraded snapshot (failed compile) ships no panes: diagnostics take the
  // place of the IR panes. Squiggles still render in the editor.
  if (snap.meta.payloadKind === "failed" || store.panes.length === 0) {
    const lineStarts = byteLineStarts(snap.source.text);
    panes.push({
      id: "diagnostics",
      label: "Diagnostics",
      paneClass: "tree",
      copyText: () => serializeDiagnostics(snap.diagnostics, lineStarts),
      mount: (body) => renderDiagnostics(body, snap.diagnostics, lineStarts),
    });
    return panes;
  }

  for (const pane of store.panes) {
    // The operator pane holds a dataflow graph — a forest of subscription trees, and
    // inputs rather than children — so it gets its own view.
    if (!isIrPane(pane)) {
      panes.push({
        id: pane.id,
        label: pane.label,
        badge: "dataflow",
        paneClass: "tree",
        copyText: () => serializeOperatorGraph(pane),
        mount: (body) => {
          // The one place the layout engine is named. `OperatorView` takes the
          // contract, so the engine reaches the pane from here and from nowhere
          // else — see `graph/NOTICE`.
          if (pane.nodes.length === 0) return;
          const view = new OperatorView(body, store, pane, new ElkLayout(), live);
          disposers.push(() => view.detail.dispose());
        },
      });
      continue;
    }
    // Holes-kind panes (still hole-typed, pre-inference) carry a badge
    // mirroring the static-no-values one.
    const holes = pane.kind === "holes";
    const root = pane.root;
    const nodesOf = () => (pane.nodes.length > 0 ? store.indicesFor(pane.id)?.nodeById : undefined);
    panes.push({
      id: pane.id,
      label: pane.label,
      badge: holes ? "pre-inference (holes)" : undefined,
      paneClass: "tree",
      copyText: () => {
        const nodes = nodesOf();
        return nodes ? serializeTree(root, nodes) : "";
      },
      mount: (body) => {
        if (pane.nodes.length > 0) new TreeView(body, store, pane.id, root);
      },
    });
  }
  if (live !== undefined) {
    // Hideable and remembered like any other pane. Pinning reveals it, which
    // `applyVisibility` already does on a hidden-to-visible transition.
    panes.push({
      id: "values",
      label: "Values",
      badge: "live",
      paneClass: "tree",
      copyText: () =>
        serializeLivePanel(livePanelState(live.get(), (id) => store.operatorLabel(id))),
      mount: (body) => {
        // The menu first, so it reads as this pane's toolbar above its rows.
        disposers.push(renderLiveMenu(body, live));
        // No origin on either selection: the gesture happened in this pane,
        // which is not one the link graph knows, so every pane should scroll to
        // what it resolved — the same reason goto-def and the operator pane's
        // reference rows pass none.
        const view = new LiveView(body, live, (id) => store.operatorLabel(id), {
          construct: (anchorId) => {
            const paneId = store.sourceAnchorPaneId;
            if (paneId) store.setSelection({ kind: "node", paneId, nodeId: anchorId });
          },
          operator: (nodeId) => {
            // `locate`, not `node`: an operator carries the span of the
            // construct that produced it, so asking the program about it
            // answers with that whole construct. This says "go to this
            // operator" and nothing more, and the operator pane scrolls it to
            // the top because it is the only row highlighted.
            const paneId = store.liveAnchorPaneId;
            if (paneId) store.setSelection({ kind: "locate", paneId, nodeId });
          },
        });
        disposers.push(() => view.dispose());
      },
    });
  }
  return panes;
}

// How long the copy button holds its post-click state before reverting.
const COPY_FEEDBACK_MS = 1200;

// The per-pane copy affordance. It reports the outcome rather than assuming
// one: `copyToClipboard` resolves false on an absent API or a refused write,
// and a silent no-op there is indistinguishable from a successful copy.
function renderCopyButton(copyText: () => string): HTMLButtonElement {
  const button = document.createElement("button");
  button.type = "button";
  button.className = "pane-copy";
  button.title = "Copy pane text";
  button.setAttribute("aria-label", "Copy pane text");
  button.textContent = "Copy";

  // Each click takes a token. A revert whose token is stale belongs to an
  // earlier click, so a second click inside the feedback window keeps its own
  // label for the full duration instead of losing it to the first one's timer.
  let latest = 0;
  button.addEventListener("click", () => {
    const token = ++latest;
    void copyToClipboard(copyText()).then((copied) => {
      button.dataset.state = copied ? "copied" : "failed";
      button.textContent = copied ? "Copied" : "Copy failed";
      setTimeout(() => {
        if (token !== latest) return;
        delete button.dataset.state;
        button.textContent = "Copy";
      }, COPY_FEEDBACK_MS);
    });
  });
  return button;
}

interface MountedPane {
  panel: HTMLElement;
  reveal: (() => void) | void;
}

// One pane: title + optional badge + copy button + scrollable body, with its
// view mounted into that body.
function renderPane(panels: HTMLElement, pane: PaneDescriptor): MountedPane {
  const panel = el("div", `panel ${pane.paneClass}`);
  // The pane's identity in the DOM, so the menu and the tests never re-derive
  // it from a class name.
  panel.dataset.paneId = pane.id;

  const head = el("div", "panel-title");
  head.appendChild(el("span", "panel-title-text", pane.label));
  if (pane.badge) head.appendChild(el("span", "pane-badge", pane.badge));
  head.appendChild(renderCopyButton(pane.copyText));
  panel.appendChild(head);

  const body = el("div", "panel-body");
  panel.appendChild(body);
  panels.appendChild(panel);

  return { panel, reveal: pane.mount(body) };
}

/**
 * Draw every pane for `store`'s payload, and answer the function that stops the
 * ones subscribed to `live`. A redraw calls it first.
 */
export function renderApp(
  root: HTMLElement,
  store: Store,
  live?: LiveStore,
  session?: EditSession,
): () => void {
  const disposers: (() => void)[] = [];
  // Set once the visibility controller exists, because pinning has to reveal
  // the pane and the controller is built from the pane list this produces.
  let reveal: ((paneId: string) => void) | null = null;
  // Built once: the tag label needs a line number, and scanning the source per
  // gesture would redo work the diagnostics list already pays for.
  const lineStarts = byteLineStarts(store.snapshot.source.text);
  const onInspect = live
    ? (nodeId: number, operators: readonly number[]) => {
        live.inspect(
          tagLabel(store, nodeId, lineStarts),
          nodeId,
          operators,
          tagSpan(store, nodeId),
        );
        reveal?.("values");
      }
    : undefined;
  const panes = describePanes(store, live, onInspect, disposers, session);

  // A storage that throws on access degrades the filter to one session.
  const storage = browserStorage();
  const visibility = new PaneVisibility(
    panes.map((pane) => pane.id),
    storage ? loadHiddenPanes(storage) : [],
  );

  root.replaceChildren();
  renderHeader(root, store.snapshot, panes, visibility, disposers, live);

  const panels = el("div", "panels");
  root.appendChild(panels);

  // Mounted in order, each panel appended before the next is built — the source
  // editor measures itself against a panel that is briefly the whole row.
  const mounted = panes.map((pane) => renderPane(panels, pane));

  const sizesKey = paneSizesKey("row");
  const sizes = new PaneSizes(
    panes.map((pane) => pane.id),
    storage ? loadPaneSizes(storage, sizesKey) : undefined,
  );
  const saveSizes = () => {
    if (storage) savePaneSizes(storage, sizesKey, sizes);
  };
  const split = new Split(
    panes.map((pane, i) => ({ id: pane.id, label: pane.label, element: mounted[i].panel })),
    sizes,
    "row",
    {
      isVisible: (id) => visibility.isVisible(id),
      canClose: (id) => visibility.canHide(id),
      close: (id) => visibility.setVisible(id, false),
      changed: () => {
        saveSizes();
        // CodeMirror's own resize observer can drop a resize (see the source
        // pane's `mount`), so a pane that changed size is measured again.
        mounted.forEach(({ reveal }, i) => {
          if (visibility.isVisible(panes[i].id)) reveal?.();
        });
      },
    },
  );

  // Hidden panes keep their views. Tearing one down would leak its store
  // subscription (neither view keeps the unsubscribe handle), lose every
  // expand/collapse in a tree, and come back blank — the views react to
  // selection *changes*, and `setSelection` early-returns on an equal one.
  const applyVisibility = (): void => {
    const lastVisible = panes.reduce(
      (last, pane, i) => (visibility.isVisible(pane.id) ? i : last),
      -1,
    );
    let reopened = false;
    mounted.forEach(({ panel, reveal }, i) => {
      const visible = visibility.isVisible(panes[i].id);
      const wasHidden = panel.classList.contains("hidden");
      panel.classList.toggle("hidden", !visible);
      // `.panel.last-visible` drops the divider on the rightmost pane. It
      // cannot be `:last-child`: that is DOM order, so hiding the rightmost
      // pane would leave a border against the window edge.
      panel.classList.toggle("last-visible", i === lastVisible);
      if (visible && wasHidden) {
        sizes.reopened(panes[i].id);
        reopened = true;
        reveal?.();
      }
    });
    split.apply();
    if (reopened) saveSizes();
  };

  // Pinning reveals the pane: an affordance that produced no visible result
  // would read as having done nothing.
  reveal = (paneId: string) => {
    visibility.setVisible(paneId, true);
  };

  visibility.subscribe(applyVisibility);
  if (storage) {
    visibility.subscribe(() => saveHiddenPanes(storage, visibility.hiddenIds()));
  }
  applyVisibility();
  return () => {
    for (const dispose of disposers) dispose();
  };
}

/**
 * Redraw the app whenever a frame names a later `main` version than the payload
 * on screen, which a reload under `--control` does.
 *
 * The payload is fetched again rather than patched: a reload rebuilds operators
 * under fresh ids, so the node tables are the new version's or wrong. At most one
 * fetch is in flight, and a version that advanced while it was is fetched next.
 *
 * `session` carries the source pane's editor across the redraw: the caret and
 * the focus always, and the reader's edit when the pane held one.
 */
export function followReloads(
  root: HTMLElement,
  live: LiveStore,
  shown: Snapshot,
  fetchSnapshot: () => Promise<Snapshot>,
  session?: EditSession,
): void {
  let drawn = shown.meta.version;
  let dispose = renderApp(root, new Store(shown), live, session);
  let fetching = false;
  const follow = async (): Promise<void> => {
    if (fetching || live.get().version <= drawn) return;
    fetching = true;
    try {
      const snap = await fetchSnapshot();
      dispose();
      const store = new Store(snap);
      live.retag((tag) => resolveTag(store, tag));
      dispose = renderApp(root, store, live, session);
      drawn = snap.meta.version;
    } catch (e) {
      // The panes keep describing the previous version, which is stale but
      // legible; a fatal screen would end a working session over one fetch.
      console.error("live: could not follow the reload", e);
      drawn = live.get().version;
    } finally {
      fetching = false;
    }
    void follow();
  };
  live.subscribe(() => void follow());
}

/**
 * Feed `live` from the run behind `snap`, or mark it `not-run` when there is
 * none.
 *
 * A payload no run produced has `meta.version` 0 (`--inspect-only`, a
 * degraded payload). Its server still accepts `/api/live` and never publishes,
 * so a socket would hold the store at `connecting` for good.
 */
export function attachLive(live: LiveStore, snap: Snapshot, open?: () => WebSocket): void {
  if (snap.meta.version === 0) {
    live.setStatus({ kind: "not-run" });
    return;
  }
  connectLive(live, open);
}

async function main(): Promise<void> {
  const root = document.getElementById("app");
  if (!root) return;
  try {
    const resp = await fetch("/api/snapshot");
    if (!resp.ok) throw new Error(`HTTP ${resp.status}`);
    // Validate the wire contract up front: a drifted backend surfaces as a
    // clear path-naming error here, not a confusing downstream crash.
    const snap = validateSnapshot(await resp.json());
    // The live channel is opened alongside the snapshot, not instead of it, and
    // its failures never reach this `catch`: a run that ended must degrade the
    // values pane, where a snapshot that would not load has nothing to show at
    // all.
    const live = new LiveStore();
    attachLive(live, snap);
    const session = (await serverReloads()) ? new EditSession(postReload()) : undefined;
    if (session) finishWithRun(live, session);
    followReloads(
      root,
      live,
      snap,
      async () => {
        const again = await fetch("/api/snapshot");
        if (!again.ok) throw new Error(`HTTP ${again.status}`);
        return validateSnapshot(await again.json());
      },
      session,
    );
  } catch (e) {
    root.replaceChildren(el("div", "fatal", `Failed to load /api/snapshot: ${String(e)}`));
  }
}

void main();
