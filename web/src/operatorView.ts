// The operator pane: the subscription graph, drawn.
//
// An edge runs from a producer to the consumer that subscribed it, which is the
// direction data moves. That is the same relation the wire calls an input, read
// the other way round: an operator's inputs are the operators it subscribes.
//
// Two kinds, both on the wire. `value` is an exclusively owned subscription and
// `share` one several consumers hold. An edge wired late — the one a
// `CycleSlot` filled, carrying `deferred` — is what closes a cycle: removing
// those makes every graph acyclic, so they are withheld from the layout and
// drawn as back edges rather than broken by the engine's heuristic.
//
// Data flows left to right. An edge enters its consumer at a port of its own, in
// the order the consumer holds its inputs, top first. Where a consumer draws two
// or more inputs, each is labelled with its role (`input`, `fn`, `0`), which is
// what says which operand an edge is. A consumer with one drawn input needs no
// label to tell its edges apart, and its role is on the edge's tooltip.
//
// Two operator kinds are suppressed rather than drawn; see `./graph/model`. A
// suppressed node keeps its id on whatever replaced it, because every id in the
// pane is a cross-pane selection target.

import type {
  GraphLayout,
  LayoutEdge,
  LayoutRequest,
  Placed,
  PlacedNode,
  Point,
} from "./graph/layout";
import { BOX, boxOf, chipText } from "./graph/box";
import { FAMILIES, type Family, familyOf, kindOf } from "./graph/family";
import { type DrawEdge, type DrawGraph, type DrawNode, drawGraphOf, isBackEdge } from "./graph/model";
import { type LiveFeed, OperatorDetailView } from "./operatorDetail";
import type { Resolved, Store } from "./store";
import type { OperatorEdge, OperatorNode, OperatorPane } from "./types";
import { isChildEdge, roleLabel, walkStarts } from "./types";
import { el, scrollWithin } from "./dom";

const INDENT = "    ";
// An edge curves in the gap between two layers, so the gap is wider than a
// right-angled route would need.
const NODE_GAP = 20;
const LAYER_GAP = 56;
const PAD = 12;
/** Height of a role label, in px. */
const LABEL_HEIGHT = 12;
/** A role label's font size, in px. It is set like a box's lines otherwise. */
const LABEL_SIZE = 9.5;
/**
 * How far a back edge bows out below the lowest node in the layers it spans.
 *
 * Reserved in the canvas's height as well as used to route the bow. The SVG
 * paints outside its box (`overflow: visible`), but painted overflow is ink
 * only — it does not extend the scrollable region of the pane, so a bow drawn
 * past the reserved height is unreachable once the graph is taller than the
 * pane.
 */
const BOW = 26;

const SVG_NS = "http://www.w3.org/2000/svg";

/**
 * Width of a text in the face the custom property `face` names (`--mono` or
 * `--ui`), at `weight` and `size` px.
 *
 * Canvas measurement where there is one, and `perChar` a character where there
 * is not. jsdom has no 2D context, and a layout that could not run under it
 * could not be asserted on. `style.css` owns the faces. A canvas font cannot
 * read `var()`, so the face is read from the document at the first measure.
 */
function measurer(
  face: string,
  weight: number,
  size: number,
  perChar: number,
): (text: string) => number {
  let width: ((text: string) => number) | null = null;
  return (text: string) => {
    width ??= textWidth(face, weight, size, perChar);
    return width(text);
  };
}

function textWidth(
  face: string,
  weight: number,
  size: number,
  perChar: number,
): (text: string) => number {
  let ctx: CanvasRenderingContext2D | null = null;
  try {
    ctx = document.createElement("canvas").getContext("2d");
  } catch {
    // jsdom implements no 2D context and says so on stderr. The estimate is
    // what makes the layout assertable there.
    ctx = null;
  }
  if (!ctx) return (text: string) => text.length * perChar;
  const family = getComputedStyle(document.documentElement).getPropertyValue(face).trim();
  // A canvas ignores a font it cannot parse and measures in its default, so
  // an unset face would size every box wrong without a word.
  if (family === "") throw new Error(`${face} is not set: the boxes cannot be measured`);
  ctx.font = `${weight} ${size}px ${family}`;
  return (text: string) => ctx.measureText(text).width;
}

/** A box's lines after the header, and its id. */
const measure = measurer("--mono", BOX.lineWeight, BOX.lineSize, 6);
/** An operator's name, which a box's header sets in the UI face. */
const measureName = measurer("--ui", BOX.nameWeight, BOX.nameSize, 7);
/** A role label beside an edge. */
const measureLabel = measurer("--mono", BOX.lineWeight, LABEL_SIZE, 5.7);

/**
 * The sizes the layout measures the drawing at, as the custom properties
 * `style.css` draws it with. The layout places every box and role label
 * before anything is drawn, so a size CSS kept for itself would draw a box at
 * one size and place it at another.
 */
export function layoutProperties(): Record<string, string> {
  const px = (n: number) => `${n}px`;
  return {
    "--layout-border": px(BOX.border),
    "--layout-pad-x": px(BOX.padX),
    "--layout-pad-y": px(BOX.padY),
    "--layout-head-line": px(BOX.headLine),
    "--layout-line": px(BOX.line),
    "--layout-head-gap": px(BOX.headGap),
    "--layout-id-pad": px(BOX.idPad),
    "--layout-swatch": px(BOX.swatch),
    "--layout-indent": px(BOX.indent),
    "--layout-name-size": px(BOX.nameSize),
    "--layout-name-weight": String(BOX.nameWeight),
    "--layout-line-size": px(BOX.lineSize),
    "--layout-line-weight": String(BOX.lineWeight),
    "--layout-label-size": px(LABEL_SIZE),
  };
}

/**
 * Mark each box that cuts a line it promises to show whole, as `data-overflow`,
 * and warn once for the drawing.
 *
 * A box is drawn at the size `boxOf` gave it and clips what does not fit. A
 * line it never cuts is its name or a line of its tiling; a constant's line is
 * cut by design. Such a line is cut when the drawing differs from what `boxOf`
 * assumed: CSS the `BOX` sizes do not cover, such as a margin or a gap, or a
 * face drawn wider than it measured. The reads follow every write, so they
 * cost one layout. jsdom lays nothing out, so nothing is marked there.
 */
function markCut(boxes: readonly HTMLElement[]): void {
  // Sizes are fractional and the scroll sizes are rounded.
  const over = (scroll: number, client: number) => scroll > client + 1;
  const whole = ".graph-head .node-label, .graph-line:not(.graph-chip)";
  const cut = boxes.filter(
    (box) =>
      over(box.scrollHeight, box.clientHeight) ||
      [...box.querySelectorAll(whole)].some((line) => over(line.scrollWidth, line.clientWidth)),
  );
  for (const box of cut) box.dataset.overflow = "";
  if (cut.length > 0) {
    console.warn(`operator graph: ${cut.length} of ${boxes.length} boxes cut a line short`);
  }
}

/** A box's first line: the operator's family, its kind and its id. */
function headLine(label: string, id: number): HTMLElement {
  const head = el("div", "graph-head");
  head.appendChild(swatchOf(familyOf(label)));
  head.appendChild(el("span", "node-label", label));
  head.appendChild(el("span", "node-id", `#${id}`));
  return head;
}

/** A family's square: `.graph-swatch` in `style.css`. */
function swatchOf(family: Family): HTMLElement {
  const swatch = el("span", "graph-swatch");
  swatch.dataset.family = family;
  return swatch;
}

function svg(tag: string, attrs: Record<string, string>): SVGElement {
  const node = document.createElementNS(SVG_NS, tag);
  for (const [k, v] of Object.entries(attrs)) node.setAttribute(k, v);
  return node;
}

// `Restrict [0,100] #4021`, or `Sink(main) #4103` for a boundary node, which has
// no tiling.
function rowText(node: OperatorNode): string {
  return node.tiling === null || node.tiling === undefined
    ? `${node.label} #${node.nodeId}`
    : `${node.label} ${node.tiling} #${node.nodeId}`;
}

interface Handle {
  /** The element carrying the highlight for this id. */
  element: HTMLElement;
  /** Position in reading order, which decides which highlight is scrolled to. */
  order: number;
}

export class OperatorView {
  private readonly store: Store;
  private readonly paneId: string;
  private readonly graph: DrawGraph;
  private readonly layout: GraphLayout;
  private readonly canvas: HTMLElement;
  /** What scrolls the graph, above or beside the detail panel. */
  private readonly scroller: HTMLElement;
  /** The selected operator's details, beside or under the graph. */
  private readonly detail: OperatorDetailView;
  /** What the drawing's lines, marks and highlights mean, under the graph. */
  private readonly key: HTMLElement;
  private readonly handles = new Map<number, Handle>();
  /** The edges drawn with their role beside them: every edge into a consumer drawing two or more. */
  private readonly labelled: Set<string>;
  private marked: HTMLElement[] = [];
  private pending: Resolved | null = null;
  private drawn = false;
  /** Bumped per `draw`, so a layout that resolves after a later one is dropped. */
  private generation = 0;
  private readonly unsubscribe: () => void;

  /**
   * The engine is injected rather than chosen here, which is what confines it
   * to the one module that names it — see `./graph/NOTICE`. `storage` keeps
   * whether the key is folded; null keeps it for the pane's life.
   */
  constructor(
    parent: HTMLElement,
    store: Store,
    pane: OperatorPane,
    layout: GraphLayout,
    storage: Pick<Storage, "getItem" | "setItem"> | null,
    live?: LiveFeed,
  ) {
    this.store = store;
    this.paneId = pane.id;
    this.graph = drawGraphOf(pane);
    this.layout = layout;
    this.labelled = labelledEdges(this.graph);

    // The graph scrolls on its own above the detail panel, so the panel stays
    // in view however far the reader has scrolled the graph.
    parent.classList.add("graph-body");
    const view = el("div", "graph-view");
    // On the view, which holds the key's samples as well as the drawing.
    for (const [name, value] of Object.entries(layoutProperties())) {
      view.style.setProperty(name, value);
    }
    this.scroller = el("div", "graph-scroll");
    view.appendChild(this.scroller);
    parent.appendChild(view);
    this.canvas = el("div", "graph-canvas");
    this.scroller.appendChild(this.canvas);
    this.key = graphKey(this.graph, this.labelled, this.paneId, storage);
    view.appendChild(this.key);
    this.detail = new OperatorDetailView(parent, store, pane, live);
    // On the canvas, which outlives every drawing: a listener bound per draw
    // accumulates one handler per paint.
    this.canvas.addEventListener("click", (event) => this.onClick(event));

    this.unsubscribe = store.subscribe((resolved) => {
      // A selection can land before the first layout resolves. Hold the last
      // one: a highlight for a node with no element yet is not a highlight
      // that should be dropped.
      if (!this.drawn) this.pending = resolved;
      else this.renderSelection(resolved);
    });

    void this.draw().catch((error: unknown) => this.drawAsList(error));
  }

  /** Release what outlives the pane's DOM: the store and `live` subscriptions. */
  dispose(): void {
    this.unsubscribe();
    this.detail.dispose();
  }

  /** Lay the graph out and draw it. Resolves when the pane is on screen. */
  async draw(): Promise<void> {
    const generation = ++this.generation;
    const placed = await this.layout.run(layoutRequestOf(this.graph, this.labelled));
    if (generation !== this.generation) return;
    this.paint(placed);
    this.finish();
  }

  /**
   * The pane with no layout: one row per operator, in wire order.
   *
   * A rejected layout would otherwise leave `drawn` false for good, and every
   * later selection would queue into `pending` that nothing reads — a pane that
   * is silently empty where every other pane degrades visibly. The rows carry
   * the ids the drawing would have, so the pane stays a selection target and a
   * cross-pane link still lands on it.
   */
  private drawAsList(error: unknown): void {
    console.error("The operator pane could not lay its graph out", error);
    this.canvas.textContent = "";
    this.handles.clear();
    // The list draws no edges, so there is nothing to key.
    this.key.hidden = true;
    this.canvas.classList.add("graph-listed");
    this.canvas.style.width = "";
    this.canvas.style.height = "";
    this.canvas.appendChild(
      el("div", "graph-failed", "Layout failed — the operators are listed in wire order."),
    );
    this.graph.nodes.forEach((node, index) => {
      this.canvas.appendChild(this.nodeElement(node, index));
    });
    // A suppressed operator is drawn on the edge that replaced it, and there
    // are no edges here. Every id in the pane is a selection target, so it gets
    // a row of its own instead.
    const tail = this.graph.nodes.length;
    for (const edge of this.graph.edges) {
      for (const id of edge.suppressed) {
        const row = el("div", "graph-node selectable");
        row.dataset.nodeId = String(id);
        row.dataset.role = "suppressed";
        row.appendChild(headLine(`on the ${edge.kind} edge #${edge.from} → #${edge.to}`, id));
        this.canvas.appendChild(row);
        this.handles.set(id, { element: row, order: tail });
      }
    }
    this.finish();
  }

  /** Accept the drawing and release the selection held while it was in flight. */
  private finish(): void {
    this.drawn = true;
    if (this.pending) {
      this.renderSelection(this.pending);
      this.pending = null;
    }
  }

  private paint(placed: Placed): void {
    this.canvas.textContent = "";
    this.handles.clear();
    this.canvas.classList.remove("graph-listed");
    // A back edge bows `BOW` below the lowest node it passes, so the canvas
    // reserves it; without a cycle there is none to reserve.
    const bowed = this.graph.edges.some(isBackEdge) ? BOW : 0;
    this.canvas.style.width = `${placed.width + PAD * 2}px`;
    this.canvas.style.height = `${placed.height + PAD * 2 + bowed}px`;

    const at = new Map(placed.nodes.map((n) => [n.id, n]));
    const wires = svg("g", { class: "graph-wires" });
    const sheet = svg("svg", {
      width: String(placed.width + PAD * 2),
      height: String(placed.height + PAD * 2),
    });
    sheet.appendChild(arrowheads(this.paneId));
    sheet.appendChild(wires);
    this.canvas.appendChild(sheet);

    const routed = new Map(placed.edges.map((e) => [e.id, e]));
    const route = new Map<string, Point[]>();
    const labels = svg("g", { class: "graph-roles" });
    for (const edge of this.graph.edges) {
      const back = isBackEdge(edge);
      const points = back ? backEdge(edge, at) : routed.get(edge.id)?.points;
      if (!points || points.length < 2) continue;
      route.set(edge.id, points);
      wires.appendChild(this.wire(edge, points));
      if (!this.labelled.has(edge.id)) continue;
      // A back edge never reaches the layout, so its label goes where it ends:
      // under the consumer, beside the bow's last leg.
      const end = points[points.length - 1];
      const label = back
        ? { x: end.x + 3, y: end.y + 1, height: LABEL_HEIGHT }
        : routed.get(edge.id)?.label;
      if (!label) continue;
      const text = svg("text", {
        x: String(label.x + PAD + 2),
        y: String(label.y + PAD + label.height / 2),
        class: "graph-role",
        "dominant-baseline": "central",
      });
      text.textContent = edge.role;
      labels.appendChild(text);
    }
    // Over the wires, so an edge that passes behind a label does not cut it.
    sheet.appendChild(labels);

    // Reading order is layout order: across first, then down. It decides which
    // of several highlights a selection scrolls to.
    const order = new Map<string, number>();
    [...placed.nodes]
      .sort((a, b) => a.x - b.x || a.y - b.y)
      .forEach((n, i) => order.set(n.id, i));

    const boxes: HTMLElement[] = [];
    for (const node of this.graph.nodes) {
      const box = at.get(String(node.id));
      if (!box) continue;
      const div = this.nodeElement(node, order.get(String(node.id)) ?? 0);
      div.style.left = `${box.x + PAD}px`;
      div.style.top = `${box.y + PAD}px`;
      div.style.width = `${box.width}px`;
      div.style.height = `${box.height}px`;
      this.canvas.appendChild(div);
      boxes.push(div);
    }
    markCut(boxes);

    // A suppressed node draws as a glyph on the edge that replaced it. The edge
    // itself is a two-pixel target; the glyph is one a reader can hit.
    for (const edge of this.graph.edges) {
      const points = route.get(edge.id);
      if (!points || !edge.suppressed.length) continue;
      const mid = isBackEdge(edge) ? midpoint(points) : curveMidpoint(points);
      edge.suppressed.forEach((id, i) => {
        const g = el("div", "graph-glyph selectable");
        g.dataset.nodeId = String(id);
        g.dataset.kind = edge.kind;
        g.style.left = `${mid.x + PAD + i * 11}px`;
        g.style.top = `${mid.y + PAD}px`;
        g.title = `#${id}, drawn on the edge that replaced it`;
        this.canvas.appendChild(g);
        const host = order.get(String(edge.to)) ?? 0;
        this.handles.set(id, { element: g, order: host });
      });
    }
  }

  /**
   * One operator's box, and the handles for every id drawn inside it.
   *
   * `order` is reading order, which decides which of several highlights a
   * selection scrolls to.
   */
  private nodeElement(node: DrawNode, order: number): HTMLElement {
    // The lines the layout sized the box for, so the drawn box is the placed one.
    const box = boxOf(node, measure, measureName);
    const div = el("div", "graph-node selectable");
    div.dataset.nodeId = String(node.id);
    div.dataset.role = node.role;
    div.appendChild(headLine(node.label, node.id));
    box.tiling.forEach((line, i) => {
      const cls = i === 0 ? "graph-line node-type" : "graph-line node-type graph-cont";
      div.appendChild(el("div", cls, line));
    });
    for (const chip of box.chips) {
      const c = el("div", "graph-line graph-chip");
      c.dataset.nodeId = String(chip.id);
      c.appendChild(el("span", "graph-chip-role", `${chip.role}: `));
      c.appendChild(el("span", "node-type", chip.text));
      c.title = `${chipText(chip)} #${chip.id}`;
      div.appendChild(c);
      this.handles.set(chip.id, { element: c, order });
    }
    div.title = node.tiling === null ? node.label : `${node.label}\n${node.tiling}`;
    this.handles.set(node.id, { element: div, order });
    return div;
  }

  private wire(edge: DrawEdge, points: Point[]): SVGElement {
    const back = isBackEdge(edge);
    const d = back ? bowPath(points) : curvePath(points);
    const cls = `graph-edge graph-edge-${edge.kind}${back ? " graph-edge-back" : ""}`;
    const head = back ? "back" : edge.kind === "share" ? "share" : "value";
    const path = svg("path", { d, class: cls, "marker-end": `url(#${arrowId(this.paneId, head)})` });
    (path as SVGElement & { dataset: DOMStringMap }).dataset.edgeId = edge.id;
    (path as SVGElement & { dataset: DOMStringMap }).dataset.from = String(edge.from);
    (path as SVGElement & { dataset: DOMStringMap }).dataset.role = edge.role;
    const title = svg("title", {});
    title.textContent = `${edge.role}${back ? " (late)" : ""}: #${edge.from} → #${edge.to}`;
    path.appendChild(title);
    return path;
  }

  private onClick(event: MouseEvent): void {
    const target = event.target as HTMLElement | null;
    const owner = target?.closest<HTMLElement>("[data-node-id]");
    if (owner) {
      const id = Number(owner.dataset.nodeId);
      this.store.setSelection({ kind: "node", paneId: this.paneId, nodeId: id }, this.paneId);
      return;
    }
    // An edge is a jump to what it comes from, so no origin: this pane scrolls
    // to the producer like any other pane does.
    const wire = target?.closest<SVGElement>("path[data-from]");
    if (wire) {
      const from = Number((wire as SVGElement & { dataset: DOMStringMap }).dataset.from);
      this.store.setSelection({ kind: "node", paneId: this.paneId, nodeId: from });
    }
  }

  // The same two highlight strengths the tree panes use: `selected` for the
  // pane's own anchor, `linked` for a node a pane link reached.
  private renderSelection(resolved: Resolved): void {
    for (const element of this.marked) element.classList.remove("selected", "linked");
    this.marked = [];

    const highlights = resolved.result.highlightsByPane.get(this.paneId);
    if (!highlights || highlights.size === 0) return;
    const primaries = resolved.primaryByPane.get(this.paneId);

    let topmost: Handle | null = null;
    for (const nodeId of highlights) {
      const handle = this.handles.get(nodeId);
      if (!handle) continue;
      handle.element.classList.add(primaries?.has(nodeId) ? "selected" : "linked");
      this.marked.push(handle.element);
      if (topmost === null || handle.order < topmost.order) topmost = handle;
    }

    // A suppressed node is highlighted where it is drawn; the layout never moves
    // under the reader, because a relayout would displace everything else they
    // were looking at.
    if (resolved.origin !== this.paneId) {
      if (topmost) scrollWithin(this.scroller, topmost.element, "center", "center");
    }
  }
}

/**
 * The pane's text, one indented line per row, for the copy button.
 *
 * Walks the wire's node table rather than the drawing, so the copy is the whole
 * graph whatever the drawing suppressed — what is drawn is a display decision,
 * and a copy that varied with it would not be reproducible.
 */
export function serializeOperatorGraph(pane: OperatorPane): string {
  const nodeById = new Map(pane.nodes.map((n) => [n.nodeId, n]));
  const lines: string[] = [];
  const walk = (id: number, edge: OperatorEdge | null, depth: number): void => {
    const node = nodeById.get(id);
    if (!node) return;
    const prefix =
      edge === null ? "" : `${roleLabel(edge.role)}: ${edge.deferred ? "late " : ""}`;
    lines.push(INDENT.repeat(depth) + prefix + rowText(node));
    for (const input of node.inputs) {
      if (isChildEdge(input)) {
        walk(input.subscribed, input, depth + 1);
      } else {
        const ref = nodeById.get(input.subscribed);
        lines.push(
          `${INDENT.repeat(depth + 1)}${roleLabel(input.role)}: → ${ref ? ref.label : "?"} #${input.subscribed}`,
        );
      }
    }
  };
  for (const start of walkStarts(pane.nodes)) walk(start, null, 0);
  return lines.join("\n");
}

/** A point in path syntax, moved by the sheet's padding. */
const xy = (p: Point) => `${p.x + PAD} ${p.y + PAD}`;

/**
 * A routed edge as a path: the chain of cubic curves the layout answers
 * (`./graph/layout`, `PlacedEdge`), or a polyline through the points of a route
 * that is not one.
 */
export function curvePath(points: Point[]): string {
  if ((points.length - 1) % 3 !== 0) {
    return points.map((p, i) => `${i === 0 ? "M" : "L"}${xy(p)}`).join(" ");
  }
  let d = `M${xy(points[0])}`;
  for (let i = 1; i < points.length; i += 3) {
    d += ` C${xy(points[i])} ${xy(points[i + 1])} ${xy(points[i + 2])}`;
  }
  return d;
}

/** The largest radius of a back edge's two corners, in px. */
const CORNER = 12;

/** A back edge's bow (`backEdge`), with its two corners rounded. */
function bowPath([a, b, c, e]: Point[]): string {
  const r = Math.min(CORNER, Math.abs(b.y - a.y) / 2, Math.abs(c.x - b.x) / 2);
  const dx = Math.sign(c.x - b.x) || 1;
  return (
    `M${xy(a)} L${xy({ x: b.x, y: b.y - r })} Q${xy(b)} ${xy({ x: b.x + dx * r, y: b.y })} ` +
    `L${xy({ x: c.x - dx * r, y: c.y })} Q${xy(c)} ${xy({ x: c.x, y: c.y - r })} L${xy(e)}`
  );
}

/**
 * Where a glyph sits on a chain of cubic curves: the join between the two
 * middle curves, or the middle curve's own midpoint where the count is odd.
 */
export function curveMidpoint(points: Point[]): Point {
  const curves = (points.length - 1) / 3;
  if (!Number.isInteger(curves) || curves === 0) return midpoint(points);
  if (curves % 2 === 0) return points[3 * (curves / 2)];
  const first = 3 * ((curves - 1) / 2);
  const [p0, p1, p2, p3] = points.slice(first, first + 4);
  return {
    x: (p0.x + 3 * p1.x + 3 * p2.x + p3.x) / 8,
    y: (p0.y + 3 * p1.y + 3 * p2.y + p3.y) / 8,
  };
}

function midpoint(points: Point[]): Point {
  if (points.length % 2 === 1) return points[(points.length - 1) / 2];
  const a = points[points.length / 2 - 1];
  const b = points[points.length / 2];
  return { x: (a.x + b.x) / 2, y: (a.y + b.y) / 2 };
}

/**
 * A back edge, bowed out below so it reads as a return.
 *
 * It leaves the producer's bottom and enters the consumer's, so the arrowhead
 * lands on a border rather than under a box. The bow clears every node whose
 * box overlaps the horizontal span it crosses, not only its two ends: nodes
 * paint over the edge sheet, so a bow through a taller node between them would
 * be hidden. A self-loop — a store whose body is a branch of its own fan —
 * leaves and enters the one box a third of its width apart.
 */
function backEdge(edge: DrawEdge, at: Map<string, PlacedNode>): Point[] | undefined {
  const a = at.get(String(edge.from));
  const b = at.get(String(edge.to));
  if (!a || !b) return undefined;
  const self = a === b;
  const from = { x: a.x + a.width * (self ? 2 / 3 : 1 / 2), y: a.y + a.height };
  const to = { x: b.x + b.width * (self ? 1 / 3 : 1 / 2), y: b.y + b.height };
  const left = Math.min(a.x, b.x);
  const right = Math.max(a.x + a.width, b.x + b.width);
  let bottom = Math.max(from.y, to.y);
  for (const n of at.values()) {
    if (n.x < right && n.x + n.width > left) bottom = Math.max(bottom, n.y + n.height);
  }
  const bow = bottom + BOW;
  return [from, { x: from.x, y: bow }, { x: to.x, y: bow }, to];
}

/**
 * What the pane asks the layout to place: every drawn box, measured, and every
 * edge but the back edges.
 *
 * A consumer's edges take ports `0..n` in the order the graph lists them, which
 * is the order the consumer holds its inputs on the wire.
 */
export function layoutRequestOf(graph: DrawGraph, labelled: Set<string>): LayoutRequest {
  const nodes = graph.nodes.map((n) => {
    const { width, height } = boxOf(n, measure, measureName);
    return { id: String(n.id), width, height };
  });
  const ports = new Map<number, number>();
  const edges = graph.edges
    .filter((e) => !isBackEdge(e))
    .map((e): LayoutEdge => {
      const port = ports.get(e.to) ?? 0;
      ports.set(e.to, port + 1);
      return {
        id: e.id,
        source: String(e.from),
        target: String(e.to),
        port,
        label: labelled.has(e.id)
          ? { text: e.role, width: measureLabel(e.role) + 4, height: LABEL_HEIGHT }
          : undefined,
      };
    });
  return { nodes, edges, nodeGap: NODE_GAP, layerGap: LAYER_GAP };
}

/**
 * The edges drawn with their role: every edge into a consumer that draws two or
 * more inputs, back edges included.
 */
export function labelledEdges(graph: DrawGraph): Set<string> {
  const into = new Map<number, DrawEdge[]>();
  for (const e of graph.edges) (into.get(e.to) ?? into.set(e.to, []).get(e.to)!).push(e);
  const labelled = new Set<string>();
  for (const edges of into.values()) {
    if (edges.length < 2) continue;
    for (const e of edges) labelled.add(e.id);
  }
  return labelled;
}

// Marker ids are document-global, so each pane names its own rather than
// resolving to another pane's.
const arrowId = (paneId: string, kind: string) => `graph-arrow-${paneId}-${kind}`;

/** One arrowhead per edge class, coloured by the same tokens as the stroke. */
function arrowheads(paneId: string): SVGElement {
  const defs = svg("defs", {});
  for (const kind of ["value", "share", "back"]) {
    const marker = svg("marker", {
      id: arrowId(paneId, kind),
      class: `graph-arrow graph-arrow-${kind}`,
      viewBox: "0 0 8 8",
      refX: "7",
      refY: "4",
      markerWidth: "7",
      markerHeight: "7",
      markerUnits: "userSpaceOnUse",
      orient: "auto-start-reverse",
    });
    marker.appendChild(svg("path", { d: "M0 0.5 L7.5 4 L0 7.5 z" }));
    defs.appendChild(marker);
  }
  return defs;
}

/** Whether the key is folded to its title, `"open"` or `"closed"`. */
export const GRAPH_KEY_OPEN_KEY = "cambra-inspector:graph-key-open:v1";

/**
 * The graph's key: the families of the operators `graph` draws, the kinds of
 * edge, the marks on them, and the two highlights. An item appears only where
 * the graph draws what it stands for.
 *
 * Each sample is styled by the rule that styles what it stands for, listed
 * beside it in `style.css`, so the key cannot disagree with the drawing. The
 * samples carry class names of their own, so a query for the drawing's edges
 * or boxes never finds the key's.
 */
function graphKey(
  graph: DrawGraph,
  labelled: Set<string>,
  paneId: string,
  storage: Pick<Storage, "getItem" | "setItem"> | null,
): HTMLElement {
  const key = el("div", "graph-key");
  key.setAttribute("aria-label", "Key to the operator graph");
  const toggle = el("button", "graph-key-toggle", "Key") as HTMLButtonElement;
  toggle.type = "button";
  const body = el("div", "graph-key-body");
  const show = (open: boolean) => {
    body.hidden = !open;
    toggle.setAttribute("aria-expanded", String(open));
  };
  show(storage?.getItem(GRAPH_KEY_OPEN_KEY) !== "closed");
  toggle.addEventListener("click", () => {
    show(body.hidden);
    storage?.setItem(GRAPH_KEY_OPEN_KEY, body.hidden ? "closed" : "open");
  });
  // The samples' arrowheads. A marker id is document-global, so the key's
  // differ from the drawing's.
  const markers = `${paneId}-key`;
  const defs = svg("svg", { width: "0", height: "0", "aria-hidden": "true" });
  defs.style.position = "absolute";
  defs.appendChild(arrowheads(markers));
  key.append(defs, toggle, body);

  const group = (title: string): HTMLElement => {
    const g = el("div", "graph-key-group");
    g.appendChild(el("div", "graph-key-title", title));
    body.appendChild(g);
    return g;
  };
  const item = (g: HTMLElement, sample: Element[], text: string) => {
    const row = el("div", "graph-key-item");
    const cell = el("span", "graph-key-sample");
    cell.append(...sample);
    row.append(cell, el("span", "graph-key-text", text));
    g.appendChild(row);
  };
  const edge = (kind: string): Element => {
    const sheet = svg("svg", { width: "30", height: "10" });
    sheet.appendChild(
      svg("path", {
        d: "M1 5 L28 5",
        class: "graph-key-edge",
        "data-kind": kind,
        "marker-end": `url(#${arrowId(markers, kind)})`,
      }),
    );
    return sheet;
  };
  /** Drop a group that drew no items: its only child is its title. */
  const keepIfAny = (g: HTMLElement) => {
    if (g.childElementCount === 1) g.remove();
  };

  const operators = group("Operators");
  // Each family's drawn kinds. `other` names its own, since the word alone
  // says nothing about them.
  const kinds = new Map<Family, Set<string>>();
  for (const n of graph.nodes) {
    const family = familyOf(n.label);
    kinds.set(family, (kinds.get(family) ?? new Set()).add(kindOf(n.label)));
  }
  for (const [family, meaning] of FAMILIES) {
    const drawn = kinds.get(family);
    if (!drawn) continue;
    const text = family === "other" ? `${meaning} (${[...drawn].join(", ")})` : meaning;
    item(operators, [swatchOf(family)], text);
  }
  if (graph.nodes.some((n) => n.chips.length > 0)) {
    item(operators, [el("span", "graph-key-chip", "fn: T")], "constant read at fn");
  }
  keepIfAny(operators);

  const forward = graph.edges.filter((e) => !isBackEdge(e));
  const edges = group("Edges");
  if (forward.some((e) => e.kind !== "share")) item(edges, [edge("value")], "owned input");
  if (forward.some((e) => e.kind === "share")) item(edges, [edge("share")], "shared input");
  if (graph.edges.some(isBackEdge)) {
    item(edges, [edge("back")], "wired late, closing a cycle");
  }
  if (graph.edges.some((e) => e.suppressed.length > 0)) {
    item(edges, [edge("value"), el("span", "graph-key-glyph")], "FanOutSlot");
  }
  if (labelled.size > 0) item(edges, [el("span", "graph-key-role", "fn")], "input the edge fills");
  keepIfAny(edges);

  const highlights = group("Highlights");
  item(highlights, [el("span", "graph-key-node selected")], "selected");
  item(highlights, [el("span", "graph-key-node linked")], "reached by a pane link");
  return key;
}
