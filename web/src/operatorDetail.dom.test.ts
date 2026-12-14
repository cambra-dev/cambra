// @vitest-environment jsdom
//
// The operator pane's detail panel: what it says about the selected operator,
// which selections it follows, and the live values it draws from the frame.

import { describe, expect, it } from "vitest";

import { allDumped, dumped, fixture, operatorPaneById } from "./__fixtures__/helpers";
import { LiveStore } from "./liveStore";
import { OperatorDetailView, operatorDetailOf } from "./operatorDetail";
import { Store } from "./store";
import type { LiveFrame, OperatorPane, Snapshot } from "./types";
import { roleLabel } from "./types";

const listMin = fixture(dumped("list_min"));

// The view coalesces live updates into one `requestAnimationFrame`.
function nextFrame(): Promise<void> {
  return new Promise((resolve) => requestAnimationFrame(() => resolve()));
}

function mount(snap: Snapshot, live?: LiveStore) {
  const body = document.createElement("div");
  document.body.appendChild(body);
  const store = new Store(snap);
  const pane = operatorPaneById(snap, "post-conversion");
  const view = new OperatorDetailView(body, store, pane, live);
  const panel = body.querySelector<HTMLElement>(".operator-detail")!;
  const select = (nodeId: number) =>
    store.setSelection({ kind: "node", paneId: pane.id, nodeId }, pane.id);
  return { store, pane, view, panel, select };
}

/** An operator with at least two inputs and a consumer, from the gallery. */
function joinOperator(): { snap: Snapshot; id: number } {
  for (const [, json] of allDumped()) {
    const snap = fixture(json);
    const pane = snap.panes.find((p) => p.kind === "operators") as OperatorPane | undefined;
    if (!pane) continue;
    const fed = new Set(pane.nodes.flatMap((n) => n.inputs.map((e) => e.subscribed)));
    const node = pane.nodes.find((n) => n.inputs.length >= 2 && fed.has(n.nodeId));
    if (node) return { snap, id: node.nodeId };
  }
  throw new Error("no gallery operator with two inputs and a consumer");
}

/** A frame in which `nodeId`'s one producer answered `value`, as its `seq`th reading. */
function frame(nodeId: number, value: string, seq = 1): LiveFrame {
  return {
    version: 1,
    published: seq + 1,
    final: false,
    nodes: [
      {
        nodeId,
        probes: [
          {
            producerId: 1,
            producer: "MapResult#1",
            shape: "DataFunction",
            completeness: "True",
            obsolete: null,
            note: null,
            seq,
            stale: false,
            total: 1,
            dropped: 0,
            rows: [{ key: "0", value, deleted: false }],
          },
        ],
      },
    ],
    sources: [],
  };
}

describe("the operator detail panel", () => {
  it("is hidden until an operator in the pane is selected", () => {
    const { panel, select, pane, store } = mount(listMin);
    expect(panel.hidden).toBe(true);
    select(pane.nodes[0].nodeId);
    expect(panel.hidden).toBe(false);
    // A selection made in the source resolves to every operator its construct
    // became, so it names none of them in particular.
    store.setSelection({ kind: "source", from: 0, to: 1 });
    expect(panel.hidden).toBe(true);
  });

  it("names the operator, what it emits, and its inputs and consumers by role", () => {
    const { snap, id } = joinOperator();
    const { panel, select, pane } = mount(snap);
    select(id);
    const node = pane.nodes.find((n) => n.nodeId === id)!;

    expect(panel.querySelector(".detail-head")?.textContent).toContain(`${node.label}#${id}`);
    expect(panel.querySelector("dd code.node-type")?.textContent).toBe(node.tiling);

    const [inputs, feeds] = [...panel.querySelectorAll(".detail-edges")];
    const rolesOf = (list: Element) =>
      [...list.querySelectorAll(".detail-role")].map((r) => r.textContent);
    const idsOf = (list: Element) =>
      [...list.querySelectorAll<HTMLElement>(".detail-jump")].map((j) => Number(j.dataset.nodeId));
    expect(rolesOf(inputs)).toEqual(node.inputs.map((e) => roleLabel(e.role)));
    expect(idsOf(inputs)).toEqual(node.inputs.map((e) => e.subscribed));
    const consumers = pane.nodes.filter((n) => n.inputs.some((e) => e.subscribed === id));
    expect([...new Set(idsOf(feeds))].sort()).toEqual(consumers.map((n) => n.nodeId).sort());
  });

  it("jumps to an input's producer, and the pane scrolls to it", () => {
    const { snap, id } = joinOperator();
    const { panel, select, pane, store } = mount(snap);
    select(id);
    const producer = pane.nodes.find((n) => n.nodeId === id)!.inputs[0].subscribed;
    panel.querySelector<HTMLElement>(`.detail-jump[data-node-id="${producer}"]`)!.click();
    const resolved = store.getResolved();
    expect(resolved.selection).toEqual({ kind: "node", paneId: pane.id, nodeId: producer });
    expect(resolved.origin).toBeNull();
    expect(panel.querySelector(".detail-head")?.textContent).toContain(`#${producer}`);
  });

  it("clears the selection when closed", () => {
    const { panel, select, pane, store } = mount(listMin);
    select(pane.nodes[0].nodeId);
    panel.querySelector<HTMLElement>(".detail-close")!.click();
    expect(store.getResolved().selection).toBeNull();
    expect(panel.hidden).toBe(true);
  });
});

describe("the panel's values", () => {
  it("draws the selected operator's rows from the frame, pinned or not", async () => {
    const live = new LiveStore();
    const { panel, select, pane } = mount(listMin, live);
    const id = pane.nodes[0].nodeId;
    const values = () =>
      [...panel.querySelectorAll(".detail-values .live-row .live-value")].map((v) => v.textContent);
    live.apply(frame(id, "41"));
    select(id);
    expect(values()).toEqual(["41"]);

    live.apply(frame(id, "42", 2));
    await nextFrame();
    expect(values()).toEqual(["42"]);
  });

  it("says why there are no values", () => {
    const live = new LiveStore();
    live.setStatus({ kind: "not-run" });
    const { panel, select, pane } = mount(listMin, live);
    select(pane.nodes[0].nodeId);
    expect(panel.querySelector(".detail-values")?.textContent).toContain("compiled, not run");
  });
});

describe("operatorDetailOf", () => {
  const pane: OperatorPane = {
    id: "post-conversion",
    label: "IR (POST-CONVERSION)",
    kind: "operators",
    nodes: [
      { label: "Constant", nodeId: 1, role: "operator", tiling: "Scalar(Int)", spans: [], rewritten: null, inputs: [] },
      { label: "InductionStore", nodeId: 2, role: "operator", tiling: "Store(UInt)",
        spans: [{ file: 0, start: 6, end: 11 }], rewritten: null,
        inputs: [{ role: { kind: "named", name: "body" }, kind: "value", deferred: true, subscribed: 3 }] },
      { label: "MapResult", nodeId: 3, role: "operator", tiling: "SF(Int)",
        spans: [], rewritten: null,
        inputs: [
          { role: { kind: "named", name: "input" }, kind: "share", deferred: false, subscribed: 2 },
          { role: { kind: "named", name: "fn" }, kind: "value", deferred: false, subscribed: 1 },
        ] },
    ],
  };

  it("lists inputs in the order the operator holds them, and marks a late edge", () => {
    const store = operatorDetailOf(pane, 2, "")!;
    expect(store.inputs).toEqual([{ role: "body", kind: "value, late", id: 3, label: "MapResult" }]);
    expect(store.feeds).toEqual([{ role: "input", kind: "share", id: 3, label: "MapResult" }]);
    const map = operatorDetailOf(pane, 3, "")!;
    expect(map.inputs.map((e) => e.role)).toEqual(["input", "fn"]);
  });

  // Spans are byte offsets, so a multi-byte character before the span moves
  // the text it names.
  it("reads the source line and text off the narrowest span's bytes", () => {
    expect(operatorDetailOf(pane, 2, "é\nab = sum\n")!.source).toEqual({ line: 2, text: "= sum" });
  });

  it("answers null for an id the pane does not hold", () => {
    expect(operatorDetailOf(pane, 99, "")).toBeNull();
  });
});
