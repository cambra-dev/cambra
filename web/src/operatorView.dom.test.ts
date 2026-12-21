// @vitest-environment jsdom
//
// DOM coverage for `OperatorView`: the operator pane draws the subscription
// graph, and it carries the cross-pane link like every other pane.
//
// The facts a drawing can get wrong, and so the ones this pins: every operator
// on the wire is reachable in the drawing even when it is not drawn as a box, a
// share is one edge rather than a second copy of the shared subgraph, a click
// reaches the panes upstream, and the pane does not scroll itself.
//
// Layout is stubbed. ELK's placement is its own concern and pinning coordinates
// here would assert the engine rather than the pane; what matters is that every
// node it returns is drawn and every id stays addressable.

import { readFileSync } from "node:fs";
import { resolve } from "node:path";

import { afterAll, afterEach, beforeAll, beforeEach, describe, expect, it, vi } from "vitest";

import {
  GRAPH_KEY_OPEN_KEY,
  OperatorView,
  curveMidpoint,
  curvePath,
  labelledEdges,
  layoutProperties,
  layoutRequestOf,
  serializeOperatorGraph,
} from "./operatorView";
import { BOX } from "./graph/box";
import { FAMILIES, familyOf } from "./graph/family";
import { drawGraphOf, isBackEdge } from "./graph/model";
import { Store } from "./store";
import { TreeView } from "./treeView";
import type { GraphLayout, LayoutEdge, LayoutRequest, Placed } from "./graph/layout";
import type { Selection } from "./store";
import type { OperatorPane, Snapshot } from "./types";
import { roleLabel } from "./types";

import {
  allDumped,
  dumped,
  fixture,
  irPaneById,
  operatorPaneById,
  stubLayout,
} from "./__fixtures__/helpers";

const listMinJson = dumped("list_min");
const polymorphicJson = dumped("polymorphic");
const sourceSharedJson = dumped("source_shared");

// `polymorphic` is the program with a fanned-out graph: three walk starts and
// a `share` edge into one of them. `list_min` is the degenerate one — one
// walk start, all value edges.
const polymorphic = fixture(polymorphicJson);
const listMin = fixture(listMinJson);
// A program that reads a source, whose reads start at input-free
// `IterateExtent`s.
const sourceShared = fixture(sourceSharedJson);
// Every gallery program with an operator graph. A program that does not compile
// has none.
const withOperators: [string, Snapshot][] = allDumped()
  .map(([file, json]): [string, Snapshot] => [
    file.replace(/\.snapshot\.json$/, ""),
    fixture(json),
  ])
  .filter(([, snap]) => snap.panes.some((p) => p.kind === "operators"));

/**
 * A layout that places every node on its own row, in the order given.
 *
 * Deterministic and dependency-free, so an assertion about the drawing is about
 * the pane rather than about ELK.
 */
class RowLayout implements GraphLayout {
  async run(request: LayoutRequest): Promise<Placed> {
    const nodes = request.nodes.map((n, i) => ({
      id: n.id,
      x: 0,
      y: i * 40,
      width: n.width,
      height: n.height,
    }));
    const at = new Map(nodes.map((n) => [n.id, n]));
    return {
      width: Math.max(0, ...nodes.map((n) => n.width)),
      height: nodes.length * 40,
      nodes,
      edges: request.edges.map((e) => {
        const a = at.get(e.source);
        const b = at.get(e.target);
        return {
          id: e.id,
          points: [
            { x: a ? a.x + a.width / 2 : 0, y: a ? a.y + a.height : 0 },
            { x: b ? b.x + b.width / 2 : 0, y: b ? b.y : 0 },
          ],
          label: e.label && { ...e.label, x: b ? b.x - e.label.width : 0, y: b ? b.y : 0 },
        };
      }),
    };
  }
}

/**
 * A layout that never places anything.
 *
 * The pane has to stay addressable when the engine fails: it is the only pane
 * whose content depends on a third-party algorithm resolving.
 */
class FailingLayout implements GraphLayout {
  async run(_request: LayoutRequest): Promise<Placed> {
    throw new Error("no layout");
  }
}

/** A `RowLayout` that records what it was asked to lay out. */
class RecordingLayout extends RowLayout {
  readonly requests: LayoutRequest[] = [];
  override async run(request: LayoutRequest): Promise<Placed> {
    this.requests.push(request);
    return super.run(request);
  }
}

/** A laid-out edge's role, which the model writes after the `|` in its id. */
function roleOf(edge: LayoutEdge): string {
  return edge.id.slice(edge.id.indexOf("|") + 1);
}

/** Let the draw the constructor started settle, success or failure. */
function settled(): Promise<void> {
  return new Promise((resolve) => setTimeout(resolve, 0));
}

const mounted: OperatorView[] = [];

afterEach(() => {
  for (const view of mounted.splice(0)) view.dispose();
  document.body.replaceChildren();
});

async function mountGraph(
  snap: Snapshot,
  paneId: string,
  storage: Pick<Storage, "getItem" | "setItem"> | null = null,
): Promise<{ store: Store; body: HTMLElement; pane: OperatorPane; view: OperatorView }> {
  const drawing = await renderGraph(snap, paneId, storage);
  mounted.push(drawing.view);
  return drawing;
}

async function renderGraph(
  snap: Snapshot,
  paneId: string,
  storage: Pick<Storage, "getItem" | "setItem"> | null,
) {
  const body = document.createElement("div");
  document.body.appendChild(body);
  const store = new Store(snap);
  const pane = operatorPaneById(snap, paneId);
  const view = new OperatorView(body, store, pane, new RowLayout(), storage);
  try {
    await view.draw();
    return { store, body, pane, view };
  } catch (error) {
    view.dispose();
    body.remove();
    throw error;
  }
}

/**
 * The store's latest selection. `Store` exposes the resolved state only through
 * `subscribe`, so a test that asserts on what a click selected records it.
 */
function watchSelection(store: Store): () => Selection {
  let latest: Selection = null;
  store.subscribe((resolved) => {
    latest = resolved.selection;
  });
  return () => latest;
}

const idsOf = (body: HTMLElement, selector: string): number[] =>
  [...body.querySelectorAll<HTMLElement>(selector)].map((e) => Number(e.dataset.nodeId));

beforeAll(() => {
  stubLayout();
});

describe("OperatorView", () => {
  it("draws every operator on the wire exactly once", async () => {
    const { body, pane } = await mountGraph(polymorphic, "post-conversion");
    const drawn = idsOf(body, "[data-node-id]").sort((a, b) => a - b);
    expect(drawn).toEqual(pane.nodes.map((n) => n.nodeId).sort((a, b) => a - b));
  });

  it("suppresses the fan slots and the constants, and keeps them addressable", async () => {
    const { body, pane } = await mountGraph(polymorphic, "post-conversion");
    const boxes = idsOf(body, ".graph-node");
    const suppressed = pane.nodes
      .filter((n) => n.label === "FanOutSlot" || n.label === "Constant")
      .map((n) => n.nodeId);
    // Something was suppressed, or this program would not exercise the rule.
    expect(suppressed.length).toBeGreaterThan(0);
    for (const id of suppressed) expect(boxes).not.toContain(id);
    // ...and every one of them is still an element a selection can land on.
    for (const id of suppressed) {
      expect(body.querySelector(`[data-node-id="${id}"]`)).not.toBeNull();
    }
  });

  it("draws a share as one edge, not a second copy of the shared subgraph", async () => {
    const { body, pane } = await mountGraph(polymorphic, "post-conversion");
    const graph = drawGraphOf(pane);
    const shares = graph.edges.filter((e) => e.kind === "share");
    expect(shares.length).toBeGreaterThan(0);
    expect(body.querySelectorAll(".graph-edge-share").length).toBe(shares.length);
    // A shared producer is drawn once however many consumers reach it.
    for (const share of shares) {
      expect(body.querySelectorAll(`.graph-node[data-node-id="${share.from}"]`).length).toBe(1);
    }
  });

  it("tells a boundary node from an operator", async () => {
    const { body, pane } = await mountGraph(listMin, "post-conversion");
    const sink = pane.nodes.find((n) => n.role === "sink");
    expect(sink).toBeDefined();
    const el = body.querySelector<HTMLElement>(`.graph-node[data-node-id="${sink!.nodeId}"]`);
    expect(el?.dataset.role).toBe("sink");
  });

  it("selects the node a reader clicks, naming this pane as the origin", async () => {
    const { store, body, pane } = await mountGraph(listMin, "post-conversion");
    const latest = watchSelection(store);
    const target = pane.nodes.find((n) => n.role === "operator")!;
    body
      .querySelector<HTMLElement>(`.graph-node[data-node-id="${target.nodeId}"]`)!
      .dispatchEvent(new MouseEvent("click", { bubbles: true }));
    expect(latest()).toEqual({
      kind: "node",
      paneId: pane.id,
      nodeId: target.nodeId,
    });
  });

  it("selects a suppressed operator from the glyph that replaced it", async () => {
    const { store, body, pane } = await mountGraph(polymorphic, "post-conversion");
    const latest = watchSelection(store);
    const branch = pane.nodes.find((n) => n.label === "FanOutSlot")!;
    const glyph = body.querySelector<HTMLElement>(`.graph-glyph[data-node-id="${branch.nodeId}"]`);
    expect(glyph).not.toBeNull();
    glyph!.dispatchEvent(new MouseEvent("click", { bubbles: true }));
    expect(latest()).toEqual({
      kind: "node",
      paneId: pane.id,
      nodeId: branch.nodeId,
    });
  });

  it("a click on an operator highlights the linked nodes upstream", async () => {
    const body = document.createElement("div");
    document.body.appendChild(body);
    const store = new Store(polymorphic);
    const pane = operatorPaneById(polymorphic, "post-conversion");
    const view = new OperatorView(body, store, pane, new RowLayout(), null);
    await view.draw();

    const treeHost = document.createElement("div");
    document.body.appendChild(treeHost);
    const upstream = irPaneById(polymorphic, "post-planning");
    new TreeView(treeHost, store, upstream.id, upstream.root);

    const sink = pane.nodes.find((n) => n.role === "sink")!;
    body
      .querySelector<HTMLElement>(`.graph-node[data-node-id="${sink.nodeId}"]`)!
      .dispatchEvent(new MouseEvent("click", { bubbles: true }));

    const here = body.querySelector<HTMLElement>(
      `.graph-node[data-node-id="${sink.nodeId}"]`,
    );
    expect(here?.classList.contains("selected")).toBe(true);
    // The gesture reached the pane upstream of this one.
    expect(treeHost.querySelectorAll(".tree-row.selected, .tree-row.linked").length)
      .toBeGreaterThan(0);
  });

  it("drops a layout that resolves after a later one", async () => {
    const pending: ((placed: Placed) => void)[] = [];
    const held: GraphLayout = {
      run: () => new Promise<Placed>((resolve) => pending.push(resolve)),
    };
    const body = document.createElement("div");
    document.body.appendChild(body);
    const pane = operatorPaneById(listMin, "post-conversion");
    const view = new OperatorView(body, new Store(listMin), pane, held, null);
    const second = view.draw();
    const request = drawGraphOf(pane).nodes.map((n) => ({ id: String(n.id), width: 80, height: 22 }));
    const placed = (width: number): Placed => ({
      width,
      height: 40 * request.length,
      nodes: request.map((n, i) => ({ ...n, x: 0, y: 40 * i })),
      edges: [],
    });
    pending[1](placed(500));
    await second;
    pending[0](placed(100));
    await settled();
    expect(body.querySelector<HTMLElement>(".graph-canvas")!.style.width).toBe(`${500 + 24}px`);
  });

  // The canvas outlives every drawing, so a listener bound per paint is a
  // second, third and fourth handler for one click.
  it("binds its click handler once, not once per draw", async () => {
    const { store, body, view } = await mountGraph(polymorphic, "post-conversion");
    const selections = vi.spyOn(store, "setSelection");
    await view.draw();
    await view.draw();

    body
      .querySelector<HTMLElement>(".graph-node")!
      .dispatchEvent(new MouseEvent("click", { bubbles: true }));
    expect(selections).toHaveBeenCalledTimes(1);
    selections.mockRestore();
  });
});

// These five checks only read the finished drawing. Render once per program,
// release its subscriptions immediately, and retain the DOM only for its suite.
describe.each(withOperators)("every gallery program > %s", (_, snap) => {
  const pane = operatorPaneById(snap, "post-conversion");
  let body: HTMLElement;
  const boxes = new Map<number, HTMLElement>();
  beforeAll(async () => {
    const drawing = await renderGraph(snap, pane.id, null);
    body = drawing.body;
    drawing.view.dispose();
    body.remove();
    for (const box of body.querySelectorAll<HTMLElement>(".graph-node[data-node-id]")) {
      boxes.set(Number(box.dataset.nodeId), box);
    }
  });
  afterAll(() => {
    boxes.clear();
    body?.replaceChildren();
  });

  it("draws every id once and lays out no cycle", () => {
    const drawn = idsOf(body, "[data-node-id]").sort((a, b) => a - b);
    expect(drawn).toEqual(pane.nodes.map((n) => n.nodeId).sort((a, b) => a - b));

    const graph = drawGraphOf(pane);
    const next = new Map<number, number[]>();
    for (const e of graph.edges.filter((e) => !isBackEdge(e))) {
      next.set(e.from, [...(next.get(e.from) ?? []), e.to]);
    }
    const state = new Map<number, "open" | "done">();
    const acyclic = (id: number): boolean => {
      if (state.get(id) === "done") return true;
      if (state.get(id) === "open") return false;
      state.set(id, "open");
      const ok = (next.get(id) ?? []).every(acyclic);
      state.set(id, "done");
      return ok;
    };
    expect(graph.nodes.every((n) => acyclic(n.id))).toBe(true);
  });

  it(
    "draws each box's whole tiling, and the lines its height was sized for",
    () => {
      const byId = new Map(pane.nodes.map((n) => [n.nodeId, n]));
      // The header and padding are the same for every box, so what a box's
      // height holds beyond its lines is one number across the pane.
      const fixed = new Set<number>();
      for (const box of boxes.values()) {
        const node = byId.get(Number(box.dataset.nodeId))!;
        const tiling = [...box.querySelectorAll(":scope > .graph-line.node-type")];
        expect(tiling.map((l) => l.textContent).join("")).toBe(node.tiling ?? "");
        const lines = box.querySelectorAll(":scope > .graph-line").length;
        fixed.add(parseFloat(box.style.height) - BOX.line * lines);
      }
      // A sinkless root has an empty operator pane and no box to measure.
      expect(fixed.size).toBe(pane.nodes.length === 0 ? 0 : 1);
    },
  );

  it(
    "each constant takes a line in its reader, by role, in the reader's input order",
    () => {
      for (const reader of pane.nodes) {
        const box = boxes.get(reader.nodeId);
        if (!box) continue;
        const drawn = [...box.querySelectorAll<HTMLElement>(":scope > .graph-chip")].map((c) => [
          Number(c.dataset.nodeId),
          c.querySelector(".graph-chip-role")?.textContent,
        ]);
        const chips = new Set(drawn.map(([id]) => id));
        const expected = reader.inputs
          .filter((e) => chips.has(e.subscribed))
          .map((e) => [e.subscribed, `${roleLabel(e.role)}: `]);
        expect(drawn).toEqual(expected);
      }
    },
  );

  const keyTexts = (body: HTMLElement): string[] =>
    [...body.querySelectorAll(".graph-key-text")].map((t) => t.textContent ?? "");

  // Each item against the drawing's own elements: an item for something the
  // graph does not draw explains nothing, and a missing one leaves a mark
  // unexplained.
  it("keys exactly what the graph draws", () => {
    const drawn = (selector: string) => body.querySelector(`.graph-canvas ${selector}`) !== null;
    const keyed = keyTexts(body);
    expect(keyed.includes("owned input")).toBe(drawn(".graph-edge-value:not(.graph-edge-back)"));
    expect(keyed.includes("shared input")).toBe(drawn(".graph-edge-share:not(.graph-edge-back)"));
    expect(keyed.includes("wired late, closing a cycle")).toBe(drawn(".graph-edge-back"));
    expect(keyed.includes("FanOutSlot")).toBe(drawn(".graph-glyph"));
    expect(keyed.includes("constant read at fn")).toBe(drawn(".graph-chip"));
    expect(keyed.includes("input the edge fills")).toBe(drawn(".graph-role"));
    expect(keyed).toContain("selected");
    expect(keyed).toContain("reached by a pane link");
    const families = (where: string) =>
      new Set(
        [...body.querySelectorAll<HTMLElement>(`${where} .graph-swatch`)].map(
          (swatch) => swatch.dataset.family,
        ),
      );
    const keyFamilies = families(".graph-key");
    const drawnFamilies = families(".graph-canvas");
    for (const [family] of FAMILIES) {
      expect(keyFamilies.has(family)).toBe(drawnFamilies.has(family));
    }
  });

  it("marks each box with its operator's family", () => {
    for (const box of body.querySelectorAll<HTMLElement>(".graph-canvas .graph-node")) {
      const label = box.querySelector(".node-label")!.textContent!;
      expect(box.querySelector<HTMLElement>(".graph-swatch")?.dataset.family).toBe(familyOf(label));
    }
  });
});

describe("an operator's inputs", () => {
  // Which operand an edge is: the port it enters at and the role beside it.
  it.each(withOperators)("%s: enter at ports in the order the consumer holds them", (_, snap) => {
    const pane = operatorPaneById(snap, "post-conversion");
    const graph = drawGraphOf(pane);
    const request = layoutRequestOf(graph, labelledEdges(graph));
    const wire = new Map(pane.nodes.map((n) => [String(n.nodeId), n]));
    const into = new Map<string, LayoutEdge[]>();
    for (const e of request.edges) into.set(e.target, [...(into.get(e.target) ?? []), e]);
    for (const [target, edges] of into) {
      const ports = edges.map((e) => e.port).sort((a, b) => a - b);
      expect(ports).toEqual(edges.map((_, i) => i));
      // A drawn edge carries its wire input's role, so the role finds the
      // input's position among the consumer's inputs.
      const held = wire.get(target)!.inputs.map((i) => roleLabel(i.role));
      const order = [...edges].sort((a, b) => a.port - b.port).map((e) => held.indexOf(roleOf(e)));
      expect(order.every((at, i) => at >= 0 && (i === 0 || at > order[i - 1]))).toBe(true);
    }
  });

  it.each(withOperators)("%s: carry their role where the consumer draws two or more", (_, snap) => {
    const graph = drawGraphOf(operatorPaneById(snap, "post-conversion"));
    const labelled = labelledEdges(graph);
    const drawn = new Map<number, number>();
    for (const e of graph.edges) drawn.set(e.to, (drawn.get(e.to) ?? 0) + 1);
    for (const e of graph.edges) expect(labelled.has(e.id)).toBe(drawn.get(e.to)! >= 2);
    const request = layoutRequestOf(graph, labelled);
    for (const e of request.edges) {
      expect(e.label?.text).toBe(labelled.has(e.id) ? roleOf(e) : undefined);
    }
  });

  // A back edge never reaches the layout, so the pane places its label itself.
  // The program is the first whose graph labels one: a transaction's commit
  // operator reads its decisions back through one.
  it("draws every label, a back edge's included", async () => {
    const [name, snap] = withOperators.find(([, snap]) => {
      const graph = drawGraphOf(operatorPaneById(snap, "post-conversion"));
      const labelled = labelledEdges(graph);
      return graph.edges.some((e) => isBackEdge(e) && labelled.has(e.id));
    }) ?? ["none", null];
    expect(name).not.toBe("none");
    const { body, pane } = await mountGraph(snap!, "post-conversion");
    const graph = drawGraphOf(pane);
    const labelled = labelledEdges(graph);
    const drawn = [...body.querySelectorAll(".graph-role")].map((t) => t.textContent).sort();
    const expected = graph.edges.filter((e) => labelled.has(e.id)).map((e) => e.role).sort();
    expect(drawn).toEqual(expected);
  });
});

describe("the copy text", () => {
  // A share edge serializes as a reference row naming its role and target.
  it("names a reference row by its role", () => {
    const text = serializeOperatorGraph(operatorPaneById(polymorphic, "post-conversion"));
    const refs = text.split("\n").filter((l) => l.includes(": → "));
    expect(refs.length).toBeGreaterThan(0);
    for (const line of refs) expect(line.trim()).toMatch(/^fan: → \w+ #\d+$/);
  });
});

describe("a layout that fails", () => {
  // Every other pane degrades visibly. Without a catch this one stays `drawn`
  // false for good, every later selection queues into `pending` that nothing
  // reads, and the reader sees an empty panel with no account of why.
  it("lists the operators and reports the failure", async () => {
    const body = document.createElement("div");
    document.body.appendChild(body);
    const store = new Store(polymorphic);
    const pane = operatorPaneById(polymorphic, "post-conversion");
    const reported = vi.spyOn(console, "error").mockImplementation(() => {});

    new OperatorView(body, store, pane, new FailingLayout(), null);
    // Selected while the layout was still in flight, so this also pins that the
    // held selection is released by the fallback and not only by a drawing.
    const sink = pane.nodes.find((n) => n.role === "sink")!;
    store.setSelection({ kind: "node", paneId: pane.id, nodeId: sink.nodeId });
    await settled();

    expect(reported).toHaveBeenCalled();
    reported.mockRestore();

    expect(body.querySelector(".graph-failed")?.textContent).toContain("Layout failed");
    // The list draws no edges, so the key would describe nothing on screen.
    expect(body.querySelector<HTMLElement>(".graph-key")?.hidden).toBe(true);
    // Every id the drawing would have carried is still a selection target.
    const drawn = new Set(idsOf(body, "[data-node-id]"));
    for (const node of pane.nodes) {
      expect(drawn.has(drawGraphOf(pane).viewItem(node.nodeId)!.id)).toBe(true);
    }
    expect(
      body
        .querySelector<HTMLElement>(`.graph-node[data-node-id="${sink.nodeId}"]`)
        ?.classList.contains("selected"),
    ).toBe(true);
  });
});

describe("a graph that reads a source", () => {
  // Every node of the pane has an element that answers for it, a suppressed one
  // through whatever replaced it. A source is not a node: its reads start at the
  // input-free `IterateExtent`s over its domain, which are drawn like any other.
  it("gives every node something that answers for it", () => {
    const pane = operatorPaneById(sourceShared, "post-conversion");
    expect(
      pane.nodes.some((n) => n.label === "IterateExtent" && n.inputs.length === 0),
    ).toBe(true);

    const graph = drawGraphOf(pane);
    for (const node of pane.nodes) {
      expect(graph.viewItem(node.nodeId)).toBeDefined();
    }
  });
});

describe("a back edge and a late one", () => {
  // The shapes are built by hand, after the ones `assert_store_edge_shapes`
  // pins on the Rust side (`tests/it/inspector_wire.rs`), so each case holds
  // the one edge it is about.
  const op = (
    nodeId: number,
    label: string,
    inputs: OperatorPane["nodes"][number]["inputs"],
    tiling: string | null = "SF(Int)",
  ): OperatorPane["nodes"][number] => ({
    label,
    nodeId,
    role: label === "Sink" ? "sink" : "operator",
    tiling,
    spans: [],
    rewritten: null,
    inputs,
  });
  const value = (name: string, subscribed: number, deferred = false) => ({
    role: { kind: "named" as const, name },
    kind: "value",
    deferred,
    subscribed,
  });
  const fan = (subscribed: number) => ({
    role: { kind: "named" as const, name: "fan" },
    kind: "share",
    deferred: false,
    subscribed,
  });
  const paneOf = (nodes: OperatorPane["nodes"]): OperatorPane => ({
    id: "post-conversion",
    label: "IR (POST-CONVERSION)",
    kind: "operators",
    nodes,
  });

  async function mountPane(pane: OperatorPane) {
    const body = document.createElement("div");
    document.body.appendChild(body);
    const snap = { ...listMin, panes: listMin.panes.map((p) => (p.id === pane.id ? pane : p)) };
    const layout = new RecordingLayout();
    const view = new OperatorView(body, new Store(snap as Snapshot), pane, layout, null);
    await view.draw();
    const laidOut = layout.requests.flatMap((r) => r.edges.map((e) => `${e.source}>${e.target}`));
    return { body, laidOut };
  }

  // The store's cycle as `for_accumulator` builds it: the body reads the
  // store back through a branch of its fan, and the store's slot holds the
  // body's root.
  const store = paneOf([
    op(1, "InductionStore", [value("body", 3, true)], "Store(UInt)"),
    op(2, "FanOutSlot", [fan(1)]),
    op(3, "UnionOperator", [value("input", 2)]),
    op(4, "FanOutSlot", [fan(1)]),
    op(5, "Sink", [value("out", 4)], null),
  ]);

  it("draws the cycle as a back edge and never lays it out", async () => {
    const { body, laidOut } = await mountPane(store);
    expect(body.querySelectorAll(".graph-edge-back").length).toBe(1);
    expect(laidOut).not.toContain("3>1");
    expect(body.querySelectorAll(".graph-node").length).toBe(3);
  });

  // The slot can hold a branch: a body whose root is a value it shares. The
  // joined edge's kind is the branch's `share`, and it is still the cycle.
  it("draws a late edge onto a branch as a back edge", async () => {
    const { body, laidOut } = await mountPane(
      paneOf([
        op(1, "InductionStore", [value("body", 6, true)], "Store(UInt)"),
        op(2, "FanOutSlot", [fan(1)]),
        op(3, "MapResult", [value("input", 2)]),
        op(6, "FanOutSlot", [fan(3)]),
        op(7, "FanOutSlot", [fan(3)]),
        op(4, "FanOutSlot", [fan(1)]),
        op(5, "Sink", [value("out", 4)], null),
        op(8, "Sink", [value("out", 7)], null),
      ]),
    );
    expect(body.querySelectorAll(".graph-edge-back").length).toBe(1);
    expect(laidOut).not.toContain("3>1");
    expect(body.querySelector(`.graph-glyph[data-node-id="6"]`)).not.toBeNull();
  });

  // A body that is the store's own branch joins into a loop on the store. The
  // edge is the only element that can answer for the branch.
  it("keeps a self-loop and the branch it replaced", async () => {
    const { body, laidOut } = await mountPane(
      paneOf([
        op(1, "InductionStore", [value("body", 2, true)], "Store(UInt)"),
        op(2, "FanOutSlot", [fan(1)]),
        op(4, "FanOutSlot", [fan(1)]),
        op(5, "Sink", [value("out", 4)], null),
      ]),
    );
    expect(body.querySelectorAll(".graph-edge-back").length).toBe(1);
    expect(laidOut).not.toContain("1>1");
    expect(body.querySelector(`.graph-glyph[data-node-id="2"]`)).not.toBeNull();
  });

  // The SVG paints outside its box, but painted overflow is ink only: it does
  // not extend the scrollable region, so a bow past the reserved height is
  // unreachable once the graph is taller than the pane.
  it("reserves the height its back edge bows into", async () => {
    const { body } = await mountPane(store);
    const canvas = body.querySelector<HTMLElement>(".graph-canvas")!;
    const reserved = Number.parseFloat(canvas.style.height);
    const reach = [...body.querySelectorAll<SVGPathElement>(".graph-edge-back")].flatMap((path) =>
      (path.getAttribute("d") ?? "")
        .split(/[\s,A-Z]+/)
        .filter((n) => n !== "")
        .map(Number)
        .filter((_, i) => i % 2 === 1),
    );
    expect(reach.length).toBeGreaterThan(0);
    expect(Math.max(...reach)).toBeLessThanOrEqual(reserved);
  });
});

describe("the graph's key", () => {
  // The samples share the drawing's styling rules but not its class names, so
  // a query for the drawing's elements counts the drawing only.
  it("holds nothing a query for the drawing would find", async () => {
    const { body } = await mountGraph(polymorphic, "post-conversion");
    const key = body.querySelector(".graph-key")!;
    const drawing = ".graph-node, .graph-edge, .graph-glyph, [data-node-id]";
    expect(key.querySelectorAll(drawing).length).toBe(0);
  });

  it("folds to its title, and stays folded across a reload", async () => {
    const entries = new Map<string, string>();
    const storage = {
      getItem: (key: string) => entries.get(key) ?? null,
      setItem: (key: string, value: string) => void entries.set(key, value),
    };
    const first = await mountGraph(polymorphic, "post-conversion", storage);
    const toggle = first.body.querySelector<HTMLButtonElement>(".graph-key-toggle")!;
    const keyBody = () => first.body.querySelector<HTMLElement>(".graph-key-body")!;
    expect(keyBody().hidden).toBe(false);
    toggle.click();
    expect(keyBody().hidden).toBe(true);
    expect(toggle.getAttribute("aria-expanded")).toBe("false");
    expect(entries.get(GRAPH_KEY_OPEN_KEY)).toBe("closed");

    const second = await mountGraph(polymorphic, "post-conversion", storage);
    expect(second.body.querySelector<HTMLElement>(".graph-key-body")!.hidden).toBe(true);
    second.body.querySelector<HTMLButtonElement>(".graph-key-toggle")!.click();
    expect(entries.get(GRAPH_KEY_OPEN_KEY)).toBe("open");
  });
});

describe("an edge's path", () => {
  const p = (x: number, y: number) => ({ x, y });
  const PAD = 12;

  it("draws one cubic curve per three points after the first", () => {
    expect(curvePath([p(0, 0), p(10, 0), p(10, 20), p(20, 20)])).toBe(
      `M${PAD} ${PAD} C${10 + PAD} ${PAD} ${10 + PAD} ${20 + PAD} ${20 + PAD} ${20 + PAD}`,
    );
  });

  it("falls back to a polyline for a route that is no chain of curves", () => {
    expect(curvePath([p(0, 0), p(20, 20)])).toBe(`M${PAD} ${PAD} L${20 + PAD} ${20 + PAD}`);
  });

  it("puts a glyph at the join of the two middle curves", () => {
    const chain = [p(0, 0), p(1, 0), p(2, 0), p(3, 3), p(4, 6), p(5, 6), p(6, 6)];
    expect(curveMidpoint(chain)).toEqual(p(3, 3));
  });

  it("puts a glyph on the middle curve where the count is odd", () => {
    expect(curveMidpoint([p(0, 0), p(0, 8), p(8, 8), p(8, 16)])).toEqual(p(4, 8));
  });
});

describe("a constant behind a lone branch", () => {
  // Its one reader is a suppressed branch, so there is no box to hold it as a
  // chip. It stays a box, and the branch a glyph on its edge.
  it("keeps both ids addressable", () => {
    const pane: OperatorPane = {
      id: "post-conversion",
      label: "IR (POST-CONVERSION)",
      kind: "operators",
      nodes: [
        { label: "Constant", nodeId: 1, role: "operator", tiling: "Scalar(Int)", spans: [], rewritten: null, inputs: [] },
        { label: "FanOutSlot", nodeId: 2, role: "operator", tiling: "SF(Int)", spans: [], rewritten: null,
          inputs: [{ role: { kind: "named", name: "fan" }, kind: "share", deferred: false, subscribed: 1 }] },
        { label: "MapResult", nodeId: 3, role: "operator", tiling: "SF(Int)", spans: [], rewritten: null,
          inputs: [{ role: { kind: "named", name: "input" }, kind: "value", deferred: false, subscribed: 2 }] },
      ],
    };
    const graph = drawGraphOf(pane);
    expect(graph.viewItem(1)).toEqual({ kind: "node", id: 1 });
    expect(graph.viewItem(2)?.kind).toBe("glyph");
  });
});

describe("the sizes the layout measures with", () => {
  // A name on one side only draws nothing: `var()` of an unset property drops
  // its declaration without an error, and jsdom lays nothing out to show it.
  it("are the properties style.css reads, and no others", () => {
    const css = readFileSync(resolve(__dirname, "style.css"), "utf8");
    const read = new Set([...css.matchAll(/var\((--layout-[a-z-]+)\)/g)].map((m) => m[1]));
    expect([...read].sort()).toEqual(Object.keys(layoutProperties()).sort());
  });

  it("are written around both the drawing and the key", async () => {
    const { body } = await mountGraph(polymorphic, "post-conversion");
    const view = body.querySelector<HTMLElement>(".graph-view")!;
    expect(view.querySelector(".graph-canvas")).not.toBeNull();
    expect(view.querySelector(".graph-key")).not.toBeNull();
    for (const [name, value] of Object.entries(layoutProperties())) {
      expect(view.style.getPropertyValue(name)).toBe(value);
    }
  });
});

describe("a box that cuts a line short", () => {
  // jsdom lays nothing out, so each test sets the sizes a browser would read.
  const withChips = withOperators.find(([, snap]) =>
    drawGraphOf(operatorPaneById(snap, "post-conversion")).nodes.some((n) => n.chips.length > 0),
  )![1];
  const marked = (body: HTMLElement) => body.querySelectorAll(".graph-node[data-overflow]").length;
  const scrollWidth = (selector: string) =>
    vi.spyOn(Element.prototype, "scrollWidth", "get").mockImplementation(function (this: Element) {
      return this.matches(selector) ? 200 : 0;
    });
  let warn: ReturnType<typeof vi.spyOn>;
  beforeEach(() => {
    warn = vi.spyOn(console, "warn").mockImplementation(() => {});
  });
  afterEach(() => vi.restoreAllMocks());

  it("is marked when its lines are taller than the box, with one warning", async () => {
    vi.spyOn(Element.prototype, "scrollHeight", "get").mockReturnValue(100);
    vi.spyOn(Element.prototype, "clientHeight", "get").mockReturnValue(50);
    const { body } = await mountGraph(polymorphic, "post-conversion");
    expect(marked(body)).toBe(body.querySelectorAll(".graph-canvas .graph-node").length);
    expect(warn).toHaveBeenCalledTimes(1);
  });

  it("is marked when its name or a line of its tiling is cut", async () => {
    scrollWidth(".node-label");
    const { body } = await mountGraph(polymorphic, "post-conversion");
    expect(marked(body)).toBe(body.querySelectorAll(".graph-canvas .graph-node").length);
  });

  it("is not marked for a constant's line, which is cut by design", async () => {
    scrollWidth(".graph-chip");
    const { body } = await mountGraph(withChips, "post-conversion");
    expect(body.querySelectorAll(".graph-chip").length).toBeGreaterThan(0);
    expect(marked(body)).toBe(0);
    expect(warn).not.toHaveBeenCalled();
  });
});
