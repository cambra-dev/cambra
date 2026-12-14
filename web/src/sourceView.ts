// The CodeMirror 6 source editor plus its interactivity.
//
// Read-only unless the page holds an `EditSession` (reload.ts), which it does
// when the server takes a reload. Then the reader edits the program and
// `Mod-Enter` reloads `main` with it. Every lookup below is over the payload's
// byte spans, which describe the compiled text, so while the document differs
// from it the pane is "edited": hover, goto-definition and selection are off,
// and no span is painted, rather than pointing at whatever text now sits at
// those bytes.
//
// All interactivity is a pure client-side lookup over the snapshot, routed
// through the store's offset bridge and per-pane indices:
//   - hover tooltips: hovered pos -> tightest IR node -> label/type(s)/provenance
//     (anchored on the post-inference pane, which carries resolved types)
//   - goto-definition: Ctrl/Cmd-click a use-site -> jump the selection to its def
//   - diagnostic squiggles: `diagnostics[]`, set on the view once at mount
//   - selection highlight: a StateField that marks the resolved source spans,
//     distinguishing the primary anchor span from transitively-linked spans
//   - syntax highlighting: the VS Code grammar, run in the page (cambraSyntax.ts)
//
// A source selection is `{ kind: "source", from, to }` over source bytes, taken
// from CodeMirror's own selection: a click leaves a caret (`from === to`) and a
// drag leaves a range. The store reseeds every pane from it, so all panes light
// up. Squiggles work on the degraded snapshot too (no IR, but diagnostics
// present).

import {
  ChangeSet,
  Compartment,
  EditorSelection,
  EditorState,
  type Extension,
  StateEffect,
  StateField,
  Text,
} from "@codemirror/state";
import {
  Decoration,
  type DecorationSet,
  EditorView,
  drawSelection,
  hoverTooltip,
  keymap,
  lineNumbers,
  type Tooltip,
} from "@codemirror/view";
import {
  history,
  historyKeymap,
  indentLess,
  indentMore,
  insertNewlineAndIndent,
} from "@codemirror/commands";
import { indentUnit } from "@codemirror/language";
import { type Diagnostic as CMDiagnostic, setDiagnostics } from "@codemirror/lint";

import { cambraSyntax, highlightNow } from "./cambraSyntax";
import { scrollDelta } from "./dom";
import type { Indices } from "./indices";
import { OffsetMap } from "./offsets";
import type { EditSession, EditStatus } from "./reload";
import { SOURCE_PANE, type Resolved, type Selection, type Store } from "./store";
import type { Diagnostic, RewriteInfo } from "./types";

// The data a hover tooltip renders at a byte offset: the tightest enclosing
// node's label, its type set (`typesAt`), its rewrite tag, and — if the position
// is a use-site — the name of the definition it resolves to (the goto-def
// affordance). Null when no node encloses the offset. Pure (no DOM / no CM), so
// it is unit-tested directly; the CM `hoverTooltip` closure calls it.
export interface HoverPayload {
  label: string;
  types: string[];
  // The node's rewrite tag, or null for a lowering root.
  rewritten: RewriteInfo | null;
  gotoDefName: string | null;
}

export function hoverPayloadAt(
  anchor: Indices,
  _offsets: OffsetMap,
  byte: number,
): HoverPayload | null {
  const nodeId = anchor.tightestNodeAt(byte);
  if (nodeId === null) return null;
  const node = anchor.nodeById.get(nodeId);
  if (!node) return null;
  const def = anchor.definitionAt(byte);
  return {
    label: node.label,
    types: anchor.typesAt(byte),
    rewritten: node.rewritten,
    gotoDefName: def ? def.name : null,
  };
}

// The selection a source-side click produces, as a caret at one byte. With
// `mods.goto` set (Ctrl/Cmd) on a use-site it is the goto-definition jump — a
// caret at the def-site's start — and otherwise a caret at the clicked byte.
// Pure, so the decision is unit-tested without CM geometry. `anchor` may be
// undefined on a degraded snapshot.
export function resolveSourceClick(
  anchor: Indices | undefined,
  byte: number,
  mods: { goto: boolean },
): Selection {
  if (mods.goto && anchor) {
    const def = anchor.definitionAt(byte);
    if (def) return { kind: "source", from: def.defSpan.start, to: def.defSpan.start };
  }
  return { kind: "source", from: byte, to: byte };
}

export interface HighlightSpan {
  from: number;
  to: number;
  primary: boolean;
}

// A StateEffect carrying the char-offset spans (or null) to highlight.
const setHighlights = StateEffect.define<HighlightSpan[] | null>();

const primaryMark = Decoration.mark({ class: "cm-sel-node" });
const linkedMark = Decoration.mark({ class: "cm-link-node" });

type Interval = { from: number; to: number };

/** Overlapping and touching intervals joined into one, ascending. */
function merge(xs: Interval[]): Interval[] {
  const out: Interval[] = [];
  for (const x of [...xs].sort((a, b) => a.from - b.from || a.to - b.to)) {
    if (x.to <= x.from) continue;
    const last = out[out.length - 1];
    if (last && x.from <= last.to) last.to = Math.max(last.to, x.to);
    else out.push({ from: x.from, to: x.to });
  }
  return out;
}

/** `a` minus `b`, both already merged and ascending. */
function subtract(a: Interval[], b: Interval[]): Interval[] {
  const out: Interval[] = [];
  let j = 0;
  for (const iv of a) {
    let from = iv.from;
    while (j < b.length && b[j].to <= from) j += 1;
    for (let k = j; k < b.length && b[k].from < iv.to; k += 1) {
      if (b[k].from > from) out.push({ from, to: Math.min(b[k].from, iv.to) });
      from = Math.max(from, b[k].to);
      if (from >= iv.to) break;
    }
    if (from < iv.to) out.push({ from, to: iv.to });
  }
  return out;
}

/**
 * The highlight spans as a **partition** of the text: no offset is covered
 * twice, and a primary region wins over a linked one.
 *
 * The marks are translucent, so a doubly-covered offset paints its colour twice
 * and reads as a third shade nobody chose. That is not hypothetical: a source
 * click seeds every pane's tightest node, and the panes disagree about extent —
 * clicking the `if` in `txn_multi_read` gives `post-inference` the statement and
 * the two downstream panes the enclosing `with` block, two primary spans
 * nesting one inside the other. Flattening first is what makes the rendered
 * shade mean "primary" or "linked" rather than "however many spans happened to
 * land here".
 */
export function flattenHighlights(spans: HighlightSpan[]): HighlightSpan[] {
  const primary = merge(spans.filter((s) => s.primary));
  const linked = subtract(
    merge(spans.filter((s) => !s.primary)),
    primary,
  );
  return [
    ...primary.map((iv) => ({ ...iv, primary: true })),
    ...linked.map((iv) => ({ ...iv, primary: false })),
  ].sort((a, b) => a.from - b.from || a.to - b.to);
}

const highlightField = StateField.define<DecorationSet>({
  create() {
    return Decoration.none;
  },
  update(deco, tr) {
    let next = deco.map(tr.changes);
    for (const e of tr.effects) {
      if (e.is(setHighlights)) {
        if (!e.value || e.value.length === 0) {
          next = Decoration.none;
        } else {
          // Flattened first, so no offset carries two translucent marks; the
          // result is already sorted by `from`, which `Decoration.set` needs.
          const ranges = flattenHighlights(e.value).map((s) =>
            (s.primary ? primaryMark : linkedMark).range(s.from, s.to),
          );
          next = ranges.length === 0 ? Decoration.none : Decoration.set(ranges, true);
        }
      }
    }
    return next;
  },
  provide: (f) => EditorView.decorations.from(f),
});

/** `text` as a CodeMirror document, split into lines at every line ending. */
function textOf(text: string): Text {
  return Text.of(text.split(/\r\n?|\n/));
}

/**
 * `diagnostics`, as byte spans into `text`, converted to CodeMirror's char
 * offsets in `text`. An empty span marks the character after it.
 */
export function editorDiagnostics(diagnostics: readonly Diagnostic[], text: string): CMDiagnostic[] {
  const offsets = new OffsetMap(text);
  const out: CMDiagnostic[] = [];
  for (const d of diagnostics) {
    if (!d.span) continue;
    const from = offsets.byteToChar(d.span.start);
    const to = offsets.byteToChar(d.span.end);
    out.push({
      from,
      to: to > from ? to : Math.min(from + 1, text.length),
      severity: d.severity === "error" ? "error" : "warning",
      message: d.message,
    });
  }
  return out;
}

/** How the reload chord is written on this platform. */
function chordLabel(): string {
  return /Mac|iPhone|iPad/.test(navigator.platform) ? "⌘⏎" : "Ctrl+Enter";
}

/**
 * The status strip's text, and the modifier class that colours it.
 *
 * A reload in flight or its refusal outranks an edit, because those are the
 * answer to the last thing the reader asked for; an edit outranks an accepted
 * reload, because the text on screen is then no longer the version that was
 * accepted.
 */
export function statusLine(
  status: EditStatus,
  edited: boolean,
): { text: string; kind: string; title?: string } {
  const chord = chordLabel();
  switch (status.kind) {
    case "reloading":
      return { text: "reloading…", kind: "busy" };
    case "rejected": {
      const marked = status.diagnostics.filter((d) => d.span !== null).length;
      if (marked > 0) {
        const errors = marked === 1 ? "1 error" : `${marked} errors`;
        return {
          text: `rejected · ${errors} underlined · the running version is unchanged`,
          kind: "error",
          title: status.message,
        };
      }
      const first = status.message.split("\n").find((l) => l.trim() !== "") ?? status.message;
      return { text: `rejected · ${first.replace(/^error: /, "")}`, kind: "error", title: status.message };
    }
    case "failed":
      return { text: `reload failed · ${status.message}`, kind: "error", title: status.message };
    case "finished":
      return { text: "the program has finished · a finished program takes no reload", kind: "idle" };
    default:
      break;
  }
  if (edited) return { text: `edited · not compiled · ${chord} reloads`, kind: "edited" };
  if (status.kind === "reloaded") {
    return { text: `reloaded · ${status.kept} of ${status.bound} operators kept`, kind: "ok" };
  }
  return { text: `${chord} reloads the running program with this text`, kind: "idle" };
}

/**
 * Scroll a position into view by moving the editor alone.
 *
 * CodeMirror's own scroll moves every scrollable ancestor up to the window, so
 * on a page that scrolls, a selection made in the graph would carry the page up
 * to the source. A pane scrolls itself and never the page (`scrollWithin` in
 * `./dom`).
 *
 * CodeMirror calls a handler in the middle of an update, where reading measured
 * coordinates throws, so the line's extent comes from its height map. Only the
 * vertical axis moves: lines wrap, so the editor never scrolls sideways.
 */
const scrollEditorOnly = EditorView.scrollHandler.of((view, range, { y, yMargin }) => {
  const line = view.lineBlockAt(range.head);
  const top = view.documentTop;
  const scroller = view.scrollDOM;
  const box = scroller.getBoundingClientRect();
  const bottom = box.top + scroller.clientHeight;
  scroller.scrollTop += scrollDelta(y, top + line.top, top + line.bottom, box.top, bottom, yMargin);
  return true;
});

export class SourceView {
  readonly view: EditorView;
  private readonly store: Store;
  // The text the payload describes. The document is `edited` while it differs.
  // Held as a `Text`, whose lines CodeMirror splits on every line ending, so a
  // CRLF source equals the document it loads into.
  private readonly compiled: Text;
  private edited: boolean;
  // Every edit made after the text the reload in flight carries; `null` when no
  // reload is in flight.
  private sinceSent: ChangeSet | null;
  private readonly session: EditSession | undefined;
  private readonly status: HTMLElement | null = null;
  private readonly releases: (() => void)[] = [];
  // Holds the editing extensions, so a run that ends can take them away.
  private readonly editability = new Compartment();
  // The post-inference pane's indices, used for hover types + goto-def. May be
  // undefined on a degraded snapshot (no panes); interactions then degrade.
  private readonly anchor: Indices | undefined;

  constructor(
    parent: HTMLElement,
    store: Store,
    // Called with the operator nodes a position reaches. Optional so a caller
    // can mount the source pane without the values pane; `main` always supplies
    // it, because `--inspect-only` holds the socket open and silent rather than
    // refusing it, and the pane says so itself.
    onInspect?: (nodeId: number, operators: readonly number[]) => void,
    // Present when the server takes a reload, and then the pane is editable.
    session?: EditSession,
  ) {
    this.store = store;
    this.session = session;
    const { offsets, snapshot } = store;
    this.compiled = textOf(snapshot.source.text);
    // A redraw carries the previous pane's edit, when it had one.
    const carried = session?.carried ?? null;
    if (session) session.carried = null;
    const doc = carried?.text != null ? textOf(carried.text) : this.compiled;
    this.edited = !doc.eq(this.compiled);
    this.sinceSent = carried?.sinceSent ?? null;
    this.anchor = store.sourceAnchorPaneId
      ? store.indicesFor(store.sourceAnchorPaneId)
      : undefined;
    const anchor = this.anchor;

    // Diagnostic squiggles. The snapshot's diagnostics are fixed and the
    // document is read-only, so they are computed here and set on the view
    // below. `linter()` is the usual route and does not fit a constant source:
    // it re-lints on a 750 ms debounce, so the squiggles arrive that late and
    // its timer dispatches into the view after the caller has dropped it.
    const diagnostics: CMDiagnostic[] = [];
    for (const d of snapshot.diagnostics) {
      if (!d.span) continue;
      const from = offsets.byteToChar(d.span.start);
      const to = offsets.byteToChar(d.span.end);
      diagnostics.push({
        from,
        to: to > from ? to : from + 1,
        severity: d.severity === "error" ? "error" : "warning",
        message: d.message,
      });
    }

    // Hover tooltip: hovered pos -> tightest node -> label / type set / prov,
    // over the post-inference pane.
    const hover = hoverTooltip((_view, pos): Tooltip | null => {
      if (!anchor || this.edited) return null;
      const byte = offsets.charToByte(pos);
      const payload = hoverPayloadAt(anchor, offsets, byte);
      if (!payload) return null;

      // The node span is only needed to position the tooltip range; the
      // rendered content all comes from the pure `payload`.
      const node = anchor.nodeById.get(anchor.tightestNodeAt(byte)!);
      const def = anchor.definitionAt(byte);
      // The narrowest span is the first one a node carries.
      const nodeSpan = node?.spans[0];
      const start = offsets.byteToChar(nodeSpan ? nodeSpan.start : byte);
      const end = nodeSpan ? offsets.byteToChar(nodeSpan.end) : pos;

      return {
        pos: start,
        end,
        above: true,
        create() {
          const dom = document.createElement("div");
          dom.className = "cm-hover";
          const label = dom.appendChild(document.createElement("div"));
          label.className = "cm-hover-label";
          label.textContent = payload.label;
          if (payload.types.length > 0) {
            const ty = dom.appendChild(document.createElement("div"));
            ty.className = "cm-hover-type";
            ty.textContent = payload.types.join(" | ");
          }
          if (payload.rewritten) {
            const prov = dom.appendChild(document.createElement("div"));
            prov.className = "cm-hover-prov";
            // Inert richer rendering of the native rewrite tag: pass · nature ·
            // label (this replaced an earlier flat provenance string).
            const { via, nature, label: rwLabel } = payload.rewritten;
            prov.textContent = `${via} · ${nature} · ${rwLabel}`;
          }
          // Discoverable goto-def: a clickable link when this position is a
          // use-site that resolves to a definition (complements Ctrl/Cmd-click).
          if (payload.gotoDefName !== null && def) {
            const link = dom.appendChild(document.createElement("button"));
            link.type = "button";
            link.className = "cm-hover-gotodef";
            link.textContent = `→ jump to definition of ${payload.gotoDefName}`;
            // mousedown (not click) so it fires before the tooltip is torn down
            // by the pointer leaving the hovered range.
            link.addEventListener("mousedown", (e) => {
              e.preventDefault();
              e.stopPropagation();
              store.setSelection(resolveSourceClick(anchor, byte, { goto: true }));
            });
          }
          // The sibling of goto-def: pin whatever operators this position
          // reaches, so the values pane shows what flows through them.
          // Offered only where it means something, the way a jump is offered
          // only at a use-site.
          const inspectNode = anchor ? anchor.tightestNodeAt(byte) : null;
          const operators = inspectNode === null ? [] : store.operatorsFor(inspectNode);
          if (onInspect && inspectNode !== null && operators.length > 0) {
            const link = dom.appendChild(document.createElement("button"));
            link.type = "button";
            link.className = "cm-hover-inspect";
            const what =
              operators.length === 1 ? "this operator" : `these ${operators.length} operators`;
            link.textContent = `→ inspect data of ${what}`;
            // mousedown, as above: click never lands, because the pointer
            // leaving the range tears the tooltip down first.
            link.addEventListener("mousedown", (e) => {
              e.preventDefault();
              e.stopPropagation();
              onInspect(inspectNode, operators);
            });
          }
          return { dom };
        },
      };
    });

    // Ctrl/Cmd-click a use-site -> goto-definition (the IDE/LSP-standard
    // gesture), which selects the def-site so all panes follow. Only that
    // gesture is handled here: a plain click and a drag both land as an
    // ordinary CodeMirror selection, which `selectionSync` below picks up.
    const interactions = EditorView.domEventHandlers({
      mousedown: (event, view) => {
        if (event.button !== 0 || this.edited) return false;
        if (!event.ctrlKey && !event.metaKey) return false;
        const pos = view.posAtCoords({ x: event.clientX, y: event.clientY });
        if (pos === null) return false;
        const byte = offsets.charToByte(pos);
        const selection = resolveSourceClick(anchor, byte, { goto: true });
        // Only a jump that actually landed elsewhere is consumed. Consuming it
        // keeps CodeMirror from placing a caret at the clicked byte, which
        // would re-enter `selectionSync` and overwrite the jump. A modified
        // click over a non-use falls through to the ordinary path.
        if (selection?.kind === "source" && selection.from !== byte) {
          store.setSelection(selection);
          event.preventDefault();
          return true;
        }
        return false;
      },
    });

    // CodeMirror owns the selection: it paints the drag and reports the range
    // even under `editable: false`, so the gesture needs no mouse handling of
    // its own and keyboard selection (shift+arrow) arrives the same way.
    //
    // Deferred through a microtask because `renderSelection` dispatches back
    // into this view, and CodeMirror refuses a dispatch made while an update is
    // in progress. The reply carries no selection change, so it does not
    // re-enter this listener.
    //
    // Every `selectionSet` update is forwarded, pointer and keyboard alike, so
    // a drag reports its range as it grows. The range is taken as the reader
    // drew it: nothing snaps it to a construct boundary, because `resolve`
    // already widens it to the construct it explains (`selectionRegion`), and
    // rewriting the reader's own range mid-drag would move the end they are
    // still dragging.
    const selectionSync = EditorView.updateListener.of((update) => {
      if (!update.selectionSet || this.edited) return;
      const range = update.state.selection.main;
      const from = offsets.charToByte(range.from);
      const to = offsets.charToByte(range.to);
      queueMicrotask(() => store.setSelection({ kind: "source", from, to }, SOURCE_PANE));
    });

    // Entering or leaving the edited state. Entering clears the selection in
    // every pane, since what it resolved is a span of the compiled text.
    const editTracking = EditorView.updateListener.of((update) => {
      if (!update.docChanged) return;
      if (this.sinceSent) this.sinceSent = this.sinceSent.compose(update.changes);
      const edited = !update.state.doc.eq(this.compiled);
      if (edited === this.edited) return;
      this.edited = edited;
      queueMicrotask(() => {
        if (edited) store.setSelection(null, SOURCE_PANE);
        this.renderSelection(store.getResolved());
        this.renderStatus();
      });
    });

    const state = EditorState.create({
      doc,
      selection: carried
        ? EditorSelection.single(
            Math.min(carried.anchor, doc.length),
            Math.min(carried.head, doc.length),
          )
        : undefined,
      extensions: [
        lineNumbers(),
        // CodeMirror draws no caret in non-editable content, so nothing showed
        // where the reader clicked; `drawSelection` draws both the caret and
        // the selection itself, and puts their colours under this app's CSS.
        drawSelection(),
        this.editability.of(editable(session)),
        ...(session ? [editTracking] : []),
        EditorView.lineWrapping,
        scrollEditorOnly,
        cambraSyntax,
        highlightField,
        hover,
        interactions,
        selectionSync,
      ],
    });
    this.view = new EditorView({ state, parent });
    highlightNow(this.view);
    // `setDiagnostics` installs the lint state field alongside the diagnostics,
    // so this one synchronous dispatch is the whole squiggle mechanism.
    this.view.dispatch(setDiagnostics(this.view.state, diagnostics));

    // Re-highlight the resolved source spans whenever the selection changes.
    store.subscribe((resolved) => this.renderSelection(resolved));

    if (session) {
      parent.classList.add("editable");
      this.status = parent.appendChild(document.createElement("div"));
      this.status.className = "edit-status";
      this.releases.push(session.subscribe((status) => this.onStatus(status)));
      // A refusal outlives the redraw a reload from elsewhere causes, so its
      // marks are put back when the document is still the text refused.
      this.onStatus(session.get());
      if (carried?.focused) this.view.focus();
    }
  }

  /** Whether the document differs from the text the payload describes. */
  get isEdited(): boolean {
    return this.edited;
  }

  private onStatus(status: EditStatus): void {
    if (status.kind === "finished" && this.view.state.facet(EditorView.editable)) {
      this.view.dispatch({ effects: this.editability.reconfigure(editable(undefined)) });
    }
    if (status.kind === "reloading") {
      const { doc } = this.view.state;
      this.sinceSent ??= ChangeSet.empty(doc.length);
    } else {
      if (status.kind === "rejected" && status.diagnostics.length > 0) {
        const marks = this.refusalMarks(status.diagnostics, status.source);
        if (marks.length > 0) this.view.dispatch(setDiagnostics(this.view.state, marks));
      }
      this.sinceSent = null;
    }
    this.renderStatus();
  }

  /**
   * A refusal's marks placed in the document: as they stand while the document
   * is still the text refused, and mapped through the edits made since it was
   * sent while those are known. Otherwise the spans describe text the document
   * no longer holds, and there are no marks.
   */
  private refusalMarks(diagnostics: readonly Diagnostic[], source: string): CMDiagnostic[] {
    const { doc } = this.view.state;
    const marks = editorDiagnostics(diagnostics, source);
    if (doc.eq(textOf(source))) return marks;
    const since = this.sinceSent;
    if (!since || since.length !== source.length || since.newLength !== doc.length) return [];
    return marks.flatMap((mark) => {
      const from = since.mapPos(mark.from, 1);
      const to = since.mapPos(mark.to, -1);
      return to > from ? [{ ...mark, from, to }] : [];
    });
  }

  private renderStatus(): void {
    if (!this.status || !this.session) return;
    const line = statusLine(this.session.get(), this.edited);
    this.status.textContent = line.text;
    this.status.dataset.kind = line.kind;
    if (line.title) this.status.title = line.title;
    else this.status.removeAttribute("title");
  }

  /**
   * Destroy the editor. CodeMirror registers listeners on `window` and
   * `document` that only `destroy` removes, and they hold the view, and through
   * it this store's snapshot, after the view leaves the page.
   */
  dispose(): void {
    for (const release of this.releases) release();
    if (this.session) {
      const { anchor, head } = this.view.state.selection.main;
      this.session.carried = {
        text: this.edited ? this.view.state.doc.toString() : null,
        anchor,
        head,
        focused: this.view.hasFocus,
        sinceSent: this.sinceSent,
      };
    }
    this.view.destroy();
  }

  /** Reflect the resolved selection as source-span highlights. */
  private renderSelection(resolved: Resolved): void {
    // The spans are bytes of the compiled text, which an edited document no
    // longer is.
    if (this.edited) {
      this.view.dispatch({ effects: setHighlights.of(null) });
      return;
    }
    const spans = resolved.result.sourceSpans;
    const pointedAt = resolved.pointedAt;
    if (spans.length === 0 && pointedAt === null) {
      this.view.dispatch({ effects: setHighlights.of(null) });
      return;
    }

    // Call on the OffsetMap object: `byteToChar` reads `this.byteAt`, so a
    // destructured `const { byteToChar } = ...` would lose its binding and throw.
    const offsets = this.store.offsets;
    const mark = (from: number, to: number, primary: boolean): HighlightSpan => ({
      from: offsets.byteToChar(from),
      to: offsets.byteToChar(to),
      primary,
    });

    // Strong is what the reader pointed at, and nothing else — never a node's
    // extent. Every span the resolution reached is a trace, including the one
    // the pointed-at bytes sit inside; `flattenHighlights` subtracts the strong
    // region out of them, so the token reads as itself and the statement around
    // it as what it resolved to.
    const highlights: HighlightSpan[] = [];
    if (pointedAt !== null) highlights.push(mark(pointedAt.from, pointedAt.to, true));
    for (const span of spans) highlights.push(mark(span.start, span.end, false));

    // Not when the selection was made here: the caret is already where the
    // reader put it, and scrolling under a drag fights the gesture. A jump —
    // goto-definition, or a click in another pane — carries a different origin
    // and does move the editor.
    const effects: StateEffect<unknown>[] = [setHighlights.of(highlights)];
    if (resolved.origin !== SOURCE_PANE && highlights.length > 0) {
      const focus = highlights.reduce((a, b) => (b.from < a.from ? b : a));
      effects.push(EditorView.scrollIntoView(focus.from, { y: "start" }));
    }
    this.view.dispatch({ effects });
  }

}

/**
 * Whether the pane takes typing, and what it adds when it does: editable while
 * `session` is present and its run has not ended.
 */
function editable(session: EditSession | undefined): Extension {
  const live = session !== undefined && !session.finished;
  return [
    EditorState.readOnly.of(!live),
    EditorView.editable.of(live),
    ...(live ? [editing(session)] : []),
  ];
}

/**
 * What an editable pane adds: indentation, undo, and the reload chord.
 *
 * `indentUnit` is two spaces, as the gallery is written. CHL is off-side-rule,
 * so a block's indentation is part of the program: `Tab` and `Shift-Tab` move
 * the selected lines by one unit, and `Enter` keeps the line's indentation.
 * `Mod-]` and `Mod-[` do the same as `Tab` and `Shift-Tab`, because `Tab` is
 * also how a keyboard leaves the editor. `defaultKeymap` is not taken: it binds
 * `Mod-Enter` to `insertBlankLine`, and `Mod-Enter` is the reload.
 */
function editing(session: EditSession): Extension {
  return [
    indentUnit.of("  "),
    history(),
    keymap.of([
      {
        key: "Mod-Enter",
        preventDefault: true,
        run: (view) => {
          void session.reload(view.state.doc.toString());
          return true;
        },
      },
      { key: "Enter", run: insertNewlineAndIndent },
      { key: "Tab", run: indentMore, shift: indentLess, preventDefault: true },
      { key: "Mod-]", run: indentMore, preventDefault: true },
      { key: "Mod-[", run: indentLess, preventDefault: true },
      ...historyKeymap,
    ]),
  ];
}
