// The operator pane's detail panel: everything the wire and the live frame say
// about the operator the reader selected, which a box has no room for.
//
// It follows a selection made in the operator pane — a click on a box, a chip or
// a glyph, or the values pane's jump to an operator — and nothing else. A
// selection made in another pane resolves to every operator its construct
// became, and the panel describes one operator.
//
// The values are the live frame's, which already carries every probed
// operator's latest rows whether or not a tag pinned it. The values pane's
// `liveLinesOf` says what they are and `lineElement` draws each line, so the two
// panes say the same thing about one producer.

import { el } from "./dom";
import type { LiveState } from "./liveStore";
import { lineElement, liveLinesOf, publishedOf } from "./liveView";
import { byteLineStarts, lineIndexOf, spanText } from "./offsets";
import type { Resolved, Store } from "./store";
import type { OperatorEdge, OperatorNode, OperatorPane } from "./types";
import { roleLabel } from "./types";

/** One input of the selected operator, or one consumer it feeds. */
export interface DetailEdge {
  /** The role the consumer reads it under. */
  role: string;
  /** `value` or `share`, and `late` for the edge that closes a cycle. */
  kind: string;
  /** The operator at the other end. */
  id: number;
  label: string;
}

/** What the panel says about one operator, from the static payload. */
export interface OperatorDetail {
  id: number;
  label: string;
  tiling: string | null;
  /** The narrowest source span the operator traces to: its line and its text. */
  source: { line: number; text: string } | null;
  /** The operators it subscribes, in the order it holds them. */
  inputs: DetailEdge[];
  /** The operators that subscribe it, in table order. */
  feeds: DetailEdge[];
}

const edgeKindText = (edge: OperatorEdge): string =>
  edge.deferred ? `${edge.kind}, late` : edge.kind;

/** The static half of the panel for `nodeId`, or `null` when the pane has no such operator. */
export function operatorDetailOf(
  pane: OperatorPane,
  nodeId: number,
  source: string,
): OperatorDetail | null {
  const byId = new Map(pane.nodes.map((n) => [n.nodeId, n]));
  const node = byId.get(nodeId);
  if (!node) return null;
  const labelOf = (id: number) => byId.get(id)?.label ?? "?";
  const feeds: DetailEdge[] = [];
  for (const consumer of pane.nodes) {
    for (const edge of consumer.inputs) {
      if (edge.subscribed !== nodeId) continue;
      feeds.push({
        role: roleLabel(edge.role),
        kind: edgeKindText(edge),
        id: consumer.nodeId,
        label: consumer.label,
      });
    }
  }
  return {
    id: node.nodeId,
    label: node.label,
    tiling: node.tiling,
    source: sourceOf(node, source),
    inputs: node.inputs.map((edge) => ({
      role: roleLabel(edge.role),
      kind: edgeKindText(edge),
      id: edge.subscribed,
      label: labelOf(edge.subscribed),
    })),
    feeds,
  };
}

/** The operator's narrowest span, as a 1-based line and the source text under it. */
function sourceOf(node: OperatorNode, source: string): OperatorDetail["source"] {
  const span = node.spans[0];
  if (!span) return null;
  return {
    line: lineIndexOf(span.start, byteLineStarts(source)) + 1,
    text: spanText(source, span.start, span.end),
  };
}

/** The live store, as far as the panel reads it. */
export interface LiveFeed {
  get(): LiveState;
  subscribe(fn: (state: LiveState) => void): () => void;
}

/** The panel. Owned by the operator pane, which hands it its container. */
export class OperatorDetailView {
  private readonly root: HTMLElement;
  private shown: OperatorDetail | null = null;
  /** The live entry last drawn, so a frame that did not touch it draws nothing. */
  private drawnLive: unknown[] = [];
  private values: HTMLElement | null = null;
  private pending = 0;
  private readonly unsubscribe: (() => void)[] = [];

  constructor(
    parent: HTMLElement,
    private readonly store: Store,
    private readonly pane: OperatorPane,
    private readonly live?: LiveFeed,
  ) {
    this.root = el("section", "operator-detail");
    this.root.hidden = true;
    parent.appendChild(this.root);
    this.unsubscribe.push(store.subscribe((resolved) => this.follow(resolved)));
    if (live) this.unsubscribe.push(live.subscribe(() => this.schedule()));
  }

  dispose(): void {
    for (const fn of this.unsubscribe) fn();
    if (this.pending !== 0) cancelAnimationFrame(this.pending);
  }

  /** The operator a selection names in this pane, or `null`. */
  private follow(resolved: Resolved): void {
    const s = resolved.selection;
    const nodeId =
      s !== null && (s.kind === "node" || s.kind === "locate") && s.paneId === this.pane.id
        ? s.nodeId
        : null;
    if (nodeId === this.shown?.id) return;
    this.shown =
      nodeId === null
        ? null
        : operatorDetailOf(this.pane, nodeId, this.store.snapshot.source.text);
    this.render();
  }

  private render(): void {
    const detail = this.shown;
    this.root.replaceChildren();
    this.values = null;
    this.drawnLive = [];
    this.root.hidden = detail === null;
    if (detail === null) return;

    const head = el("div", "detail-head");
    head.appendChild(el("span", "node-label", detail.label));
    head.appendChild(el("span", "node-id", `#${detail.id}`));
    // The panel describes the selection, so closing it clears the selection;
    // hiding it alone would leave no way back, since re-selecting the same
    // operator is not a change the store reports.
    const close = el("button", "detail-close", "×") as HTMLButtonElement;
    close.type = "button";
    close.title = "Clear the selection";
    close.setAttribute("aria-label", "Clear the selection");
    close.addEventListener("click", () => this.store.setSelection(null));
    head.appendChild(close);
    this.root.appendChild(head);

    const grid = el("dl", "detail-grid");
    if (detail.tiling !== null) this.field(grid, "emits", el("code", "node-type", detail.tiling));
    if (detail.source !== null) {
      const at = el("span", "detail-source");
      at.appendChild(el("span", "detail-line", `line ${detail.source.line}`));
      at.appendChild(el("code", "detail-source-text", detail.source.text));
      this.field(grid, "from", at);
    }
    this.field(grid, "inputs", this.edgeList(detail.inputs, "none: it reads no operator"));
    this.field(grid, "feeds", this.edgeList(detail.feeds, "none: nothing reads it"));
    this.values = el("div", "detail-values");
    this.field(grid, "values", this.values);
    this.root.appendChild(grid);
    this.renderValues();
  }

  private field(grid: HTMLElement, name: string, value: HTMLElement): void {
    grid.appendChild(el("dt", undefined, name));
    const dd = el("dd");
    dd.appendChild(value);
    grid.appendChild(dd);
  }

  /** Edges as rows, each naming the operator at its other end as a jump to it. */
  private edgeList(edges: DetailEdge[], empty: string): HTMLElement {
    const list = el("div", "detail-edges");
    if (edges.length === 0) {
      list.appendChild(el("span", "detail-missing", empty));
      return list;
    }
    for (const edge of edges) {
      const row = el("div", "detail-edge");
      row.appendChild(el("span", "detail-role", edge.role));
      row.appendChild(el("span", "detail-kind", edge.kind));
      const jump = el("button", "detail-jump") as HTMLButtonElement;
      jump.type = "button";
      jump.dataset.nodeId = String(edge.id);
      jump.title = `Select ${edge.label} #${edge.id}`;
      jump.appendChild(el("span", "node-label", edge.label));
      jump.appendChild(el("span", "node-id", `#${edge.id}`));
      // No origin: the operator is elsewhere in this pane, so the pane scrolls
      // to it, as a click on an edge does.
      jump.addEventListener("click", () =>
        this.store.setSelection({ kind: "node", paneId: this.pane.id, nodeId: edge.id }),
      );
      row.appendChild(jump);
      list.appendChild(row);
    }
    return list;
  }

  /** Coalesce frames into one paint, as the values pane does. */
  private schedule(): void {
    if (this.pending !== 0) return;
    this.pending = requestAnimationFrame(() => {
      this.pending = 0;
      this.renderValues();
    });
  }

  private renderValues(): void {
    const detail = this.shown;
    const box = this.values;
    if (detail === null || box === null) return;
    if (!this.live) {
      box.replaceChildren(el("span", "detail-missing", "static (no values)"));
      return;
    }
    const state = this.live.get();
    // A frame replaces the entries it names and keeps the rest, so an entry
    // that is the same object is the same answer.
    const key = [
      state.status.kind,
      publishedOf(state.status),
      state.nodes.get(detail.id),
      state.sources.get(detail.id),
    ];
    if (key.length === this.drawnLive.length && key.every((k, i) => k === this.drawnLive[i])) return;
    this.drawnLive = key;
    const { note, lines } = liveLinesOf(state, detail.id, detail.label);
    box.replaceChildren(...lines.map(lineElement));
    if (note !== null) box.prepend(el("span", "detail-missing", note));
  }
}
