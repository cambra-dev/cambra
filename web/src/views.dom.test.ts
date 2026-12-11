// @vitest-environment jsdom
//
// View-integration test (the one that would have caught Bug 1). Mounts the REAL
// SourceView + per-pane TreeViews over a gallery program's payload, then drives the shared
// selection in both directions and asserts the cross-link reaches the DOM:
//   - a tree-node selection -> source span highlight (.cm-sel-node) + tree row
//   - a source selection      -> every tree pane highlights its node
//
// This is exactly the store->view subscriber path Bug 1 lived in: SourceView is
// the first subscriber, and its `renderSelection` threw (unbound `byteToChar`),
// aborting `setSelection`'s listener loop so NO pane updated. With the binding
// bug present this test fails (the source highlight never appears / the loop
// throws); with the fix it passes.

import { EditorSelection } from "@codemirror/state";
import { EditorView } from "@codemirror/view";
import { afterEach, beforeAll, beforeEach, describe, expect, it, vi } from "vitest";

import { renderApp } from "./main";
import { Store } from "./store";
import type { Resolved } from "./store";
import { SourceView } from "./sourceView";
import { TreeView, serializeTree } from "./treeView";

import { serializeOperatorGraph } from "./operatorView";

import { dumped, fixture, irPaneById, operatorPaneById, stubLayout, theNode } from "./__fixtures__/helpers";
import { isIrPane } from "./types";
import type { Snapshot } from "./types";

const arithmeticJson = dumped("udf_closure");
const listMinJson = dumped("list_min");

const listMin = fixture(listMinJson);
const arithmetic = fixture(arithmeticJson);
const listStart = listMin.source.text.indexOf("[1, 2, 3, 4]") + 1;
// The tree-shaped panes. The layout draws every pane; these tests drive the
// source<->tree link, and the operator pane's own rendering is covered in
// operatorView.dom.test.ts.
const treePanes = listMin.panes.filter(isIrPane);

/** Where `placeRowsBelow` puts every row, in px below its pane's top. */
const ROW_TOP = 100;

/**
 * Put every row of a tree pane `ROW_TOP` below the pane's top. jsdom lays
 * nothing out, so without this a pane that scrolls to a row moves by nothing;
 * with it, the pane's `scrollTop` says whether it scrolled.
 */
function placeRowsBelow(body: HTMLElement): void {
  for (const row of body.querySelectorAll<HTMLElement>(".tree-row")) {
    row.getBoundingClientRect = () => new DOMRect(0, ROW_TOP, 100, 18);
  }
}

// Mount the source view and one tree pane per tree-shaped pane entry into a
// fresh container, returning the store and the per-pane tree-pane DOM roots.
function mountApp(snap: Snapshot): {
  store: Store;
  source: HTMLElement;
  sourceView: SourceView;
  trees: Map<string, HTMLElement>;
} {
  const root = document.createElement("div");
  document.body.appendChild(root);

  const store = new Store(snap);

  const sourceBody = document.createElement("div");
  root.appendChild(sourceBody);
  // SourceView is constructed FIRST (as in main.ts) — the ordering that let
  // Bug 1's throw starve every later subscriber.
  const sourceView = new SourceView(sourceBody, store);

  const trees = new Map<string, HTMLElement>();
  // The tree panes only. `TreeView` cannot draw a graph, and these tests assert
  // the source<->tree direction of the link; the operator pane's half of it is
  // asserted in operatorView.dom.test.ts.
  for (const pane of store.panes.filter(isIrPane)) {
    const body = document.createElement("div");
    root.appendChild(body);
    trees.set(pane.id, body);
    if (pane.nodes.length > 0) new TreeView(body, store, pane.id, pane.root);
  }
  return { store, source: sourceBody, sourceView, trees };
}

describe("view integration: cross-pane source<->tree linking", () => {
  beforeAll(stubLayout);

  it("a tree-node selection highlights the source span AND the tree rows", () => {
    const { store, source, trees } = mountApp(listMin);
    const pre = irPaneById(listMin, "pre-inference");
    const lit = theNode(pre, "Lit(Int(1))"); // identity across panes

    store.setSelection({ kind: "node", paneId: "pre-inference", nodeId: lit.nodeId });

    // (i) The source editor picked up a node-selection decoration.
    expect(source.querySelectorAll(".cm-sel-node, .cm-link-node").length).toBeGreaterThan(0);

    // (ii) Each of the three tree panes highlights the node (identity twins).
    for (const [, body] of trees) {
      expect(body.querySelectorAll(".tree-row.selected, .tree-row.linked").length).toBeGreaterThan(0);
    }
  });

  it("a source selection highlights every tree pane (reverse direction)", () => {
    const { store, trees } = mountApp(listMin);
    const pre = irPaneById(listMin, "pre-inference");
    const lit = theNode(pre, "Lit(Int(1))");

    // posAtCoords is unusable in jsdom (no layout); drive the store directly,
    // which is the exact code path the bug lived in.
    store.setSelection({ kind: "source", from: lit.spans[0]!.start, to: lit.spans[0]!.start });

    for (const [, body] of trees) {
      expect(body.querySelectorAll(".tree-row.selected, .tree-row.linked").length).toBeGreaterThan(0);
    }
  });

  it("a dragged range in the editor selects every node it covers", async () => {
    // The real gesture: CodeMirror owns the selection, and `selectionSync`
    // turns it into a store selection. Dispatching a range is what a drag
    // leaves behind, and needs no layout — unlike posAtCoords.
    const { store, source, sourceView } = mountApp(listMin);

    // Drag from the first literal to the end of the third, excluding the enclosing list.
    sourceView.view.dispatch({ selection: { anchor: listStart, head: listStart + 7 } });
    await Promise.resolve(); // `selectionSync` defers through a microtask

    const resolved = store.getResolved();
    expect(resolved.selection).toEqual({ kind: "source", from: listStart, to: listStart + 7 });

    // Anchors live on the anchor pane now, not on every pane.
    const anchorPane = irPaneById(listMin, "post-inference");
    const names = (label: string): number => theNode(anchorPane, label).nodeId;
    const anchors = [...resolved.primaryByPane.get("post-inference")!].sort((a, b) => a - b);
    for (const label of ["Lit(Int(1))", "Lit(Int(2))", "Lit(Int(3))"]) {
      expect(anchors, `${label} is an anchor`).toContain(names(label));
    }
    expect(anchors).not.toContain(names("Lit(Int(4))"));
    // One strong region: the dragged range itself. Strong is what the reader
    // pointed at, and a drag points at one contiguous run of text — the nodes
    // inside it are what it *resolved* to, and read as traces.
    expect(source.querySelectorAll(".cm-sel-node").length).toBe(1);
    expect(resolved.pointedAt).toEqual({ from: listStart, to: listStart + 7 });
  });

  it("a caret in the editor selects one node, as a click always did", async () => {
    const { store, sourceView } = mountApp(listMin);
    sourceView.view.dispatch({ selection: { anchor: listStart, head: listStart } });
    await Promise.resolve();

    const resolved = store.getResolved();
    expect(resolved.selection).toEqual({ kind: "source", from: listStart, to: listStart });
    // A caret points at the token under it — `1` — and resolves to the node
    // that token sits in. The node is an anchor; so are its images, which a
    // round trip can bring back into this pane, so containment is the claim.
    expect(resolved.pointedAt).toEqual({ from: listStart, to: listStart + 1 });
    const anchorPane = irPaneById(listMin, "post-inference");
    expect([...resolved.primaryByPane.get("post-inference")!]).toContain(
      theNode(anchorPane, "Lit(Int(1))").nodeId,
    );
  });

  it("draws only the clicked pane's span strongly when panes disagree on extent", () => {
    // The behaviour `txn_multi_read` exposed: the panes disagree about how much
    // source a node claims, so reading every pane's anchor as primary drew the
    // widest of them strongly and a click anywhere inside it looked the same.
    // Widening one downstream twin reproduces the disagreement over a real
    // payload.
    //
    // Widen the literal `1`'s post-channelize twin to cover `1, 2`. Clicking the literal
    // must draw `1` strongly and the rest of the wider span lightly, not the
    // whole of `1, 2` strongly.
    const snap = structuredClone(listMin) as Snapshot;
    const twin = theNode(irPaneById(snap, "post-channelize"), "Lit(Int(1))");
    twin.spans = [{ file: 0, start: listStart, end: listStart + 4 }];

    const root = document.createElement("div");
    document.body.appendChild(root);
    const store = new Store(snap);
    new SourceView(root, store);

    store.setSelection({ kind: "source", from: listStart, to: listStart });

    const strong = [...root.querySelectorAll(".cm-sel-node")].map((e) => e.textContent).join("");
    const light = [...root.querySelectorAll(".cm-link-node")].map((e) => e.textContent).join("");
    expect(strong).toBe("1");
    expect(light).toBe(", 2");
  });

  it("says so in a pane that holds no part of the selection", () => {
    // `ExprStmt` is rewritten away by channelize, so a click on a statement has
    // no counterpart downstream: `post-channelize` lights up entirely as
    // traces. A pane of amber rows with no explanation reads as a fault, so the
    // pane says which it is. The function declaration is such a selection.
    const snap = arithmetic;
    const root = document.createElement("div");
    document.body.appendChild(root);
    const store = new Store(snap);
    const pane = irPaneById(snap, "post-channelize");
    const body = document.createElement("div");
    root.appendChild(body);
    new TreeView(body, store, pane.id, pane.root);

    let latest: Resolved | null = null;
    store.subscribe((r) => {
      latest = r;
    });

    // Highlights but no anchor: the pane says so.
    const at = snap.source.text.indexOf("def f");
    store.setSelection({ kind: "source", from: at, to: at });
    expect(latest!.result.highlightsByPane.get(pane.id)?.size ?? 0).toBeGreaterThan(0);
    expect(latest!.primaryByPane.get(pane.id)?.size ?? 0).toBe(0);
    expect(body.querySelector(".no-anchor-notice")).not.toBeNull();

    // An anchor in this pane: no notice.
    const anchored = [...(latest!.result.highlightsByPane.get(pane.id) ?? [])][0];
    store.setSelection({ kind: "node", paneId: pane.id, nodeId: anchored }, pane.id);
    expect(latest!.primaryByPane.get(pane.id)?.size ?? 0).toBeGreaterThan(0);
    expect(body.querySelector(".no-anchor-notice")).toBeNull();

    // Nothing selected: no notice either.
    store.setSelection(null);
    expect(body.querySelector(".no-anchor-notice")).toBeNull();
  });

  it("the pane a selection came from does not scroll itself", () => {
    const { store, trees } = mountApp(listMin);
    for (const body of trees.values()) placeRowsBelow(body);

    const origin = "post-inference";
    const lit = theNode(irPaneById(listMin, origin), "Lit(Int(1))");
    store.setSelection({ kind: "node", paneId: origin, nodeId: lit.nodeId }, origin);

    expect(trees.get(origin)!.scrollTop).toBe(0);
    for (const [id, body] of trees) {
      if (id !== origin) expect(body.scrollTop, `${id} scrolls`).toBe(ROW_TOP);
    }
  });

  it("a selection scrolls the panes and never the page", () => {
    // `scrollIntoView` moves every scrollable ancestor, the page included, so
    // no pane may call it: a selection in one pane would carry the page away
    // from it.
    const page = vi.spyOn(Element.prototype, "scrollIntoView");
    const { store, trees } = mountApp(listMin);
    for (const body of trees.values()) placeRowsBelow(body);
    const lit = theNode(irPaneById(listMin, "post-inference"), "Lit(Int(1))");
    store.setSelection({ kind: "node", paneId: "post-inference", nodeId: lit.nodeId });
    expect([...trees.values()].some((body) => body.scrollTop > 0)).toBe(true);
    expect(page).not.toHaveBeenCalled();
  });

  it("a source scroll moves the editor alone, at the line it scrolls to", () => {
    // CodeMirror's own scroll moves the window too; the editor's handler
    // answers every scroll, so that one never runs.
    const { sourceView } = mountApp(listMin);
    const view = sourceView.view;
    const [handler] = view.state.facet(EditorView.scrollHandler);
    const line = view.state.doc.line(Math.min(3, view.state.doc.lines));
    const answered = handler(view, EditorSelection.cursor(line.from), {
      x: "nearest",
      y: "start",
      xMargin: 0,
      yMargin: 0,
    });
    expect(answered).toBe(true);
    expect(view.lineBlockAt(line.from).top).toBeGreaterThan(0);
    expect(view.scrollDOM.scrollTop).toBe(view.lineBlockAt(line.from).top);
  });

  it("re-selecting the same node from elsewhere scrolls the pane that held it", () => {
    // The "go to this node" gestures — an operator-pane reference row, a
    // repeated goto-definition, the hover jump — dispatch the selection with no
    // origin so every pane scrolls, including the one the reader is in. When
    // that node is already the selection, only the origin differs; comparing
    // the selection alone swallowed the gesture and nothing moved.
    const { store, trees } = mountApp(listMin);
    const origin = "post-inference";
    const lit = theNode(irPaneById(listMin, origin), "Lit(Int(1))");

    // Clicked here: this pane deliberately does not scroll.
    store.setSelection({ kind: "node", paneId: origin, nodeId: lit.nodeId }, origin);
    placeRowsBelow(trees.get(origin)!);

    // Same node, no origin: "take me there".
    let latest: Resolved | null = null;
    store.subscribe((r) => {
      latest = r;
    });
    store.setSelection({ kind: "node", paneId: origin, nodeId: lit.nodeId });
    expect(latest!.origin).toBeNull();
    expect(trees.get(origin)!.scrollTop).toBe(ROW_TOP);
  });

  it("a jump scrolls every pane, including the one it came from", () => {
    // Goto-definition and the operator pane's reference rows mean "go there",
    // so they pass no origin and the pane holding the target moves too.
    const { store, trees } = mountApp(listMin);
    const target = "post-inference";
    placeRowsBelow(trees.get(target)!);

    const lit = theNode(irPaneById(listMin, target), "Lit(Int(1))");
    store.setSelection({ kind: "node", paneId: target, nodeId: lit.nodeId });

    expect(trees.get(target)!.scrollTop).toBe(ROW_TOP);
  });

  it("a source selection produces a primary source highlight (.cm-sel-node)", () => {
    const { store, source } = mountApp(listMin);
    const pre = irPaneById(listMin, "pre-inference");
    const lit = theNode(pre, "Lit(Int(1))");

    store.setSelection({ kind: "source", from: lit.spans[0]!.start, to: lit.spans[0]!.start });
    expect(source.querySelectorAll(".cm-sel-node").length).toBeGreaterThan(0);
  });
});

// The holes-pane (pre-inference) row's resolved type must NOT render inline (the `→` glyph
// was confusable with `⇒`/`⇀`); it shows on hover as a tooltip instead.
function rowByNodeId(treeBody: HTMLElement, nodeId: number): HTMLElement | null {
  for (const row of treeBody.querySelectorAll<HTMLElement>(".tree-row")) {
    if (row.querySelector(".node-id")?.textContent === `#${nodeId}`) return row;
  }
  return null;
}

describe("pre-inference resolved-type display (Bug 2)", () => {
  it("shows the resolved type as a hover tooltip on a pre-inference row", () => {
    const { store, trees } = mountApp(listMin);
    const pre = trees.get("pre-inference")!;
    const lit = theNode(irPaneById(listMin, "pre-inference"), "Lit(Int(1))");
    // Sanity: this hole resolves downstream to the literal's singleton type.
    expect(store.resolvedTypesFor("pre-inference", lit.nodeId)).toEqual(["Int@1"]);

    const row = rowByNodeId(pre, lit.nodeId);
    expect(row).not.toBeNull();
    expect(document.querySelector(".node-resolved-tooltip")).toBeNull();

    row!.dispatchEvent(new MouseEvent("mouseenter", { bubbles: true }));
    const tip = document.querySelector(".node-resolved-tooltip");
    expect(tip).not.toBeNull();
    expect(tip!.textContent).toBe("`_` resolves to `Int@1`");

    row!.dispatchEvent(new MouseEvent("mouseleave", { bubbles: true }));
    expect(document.querySelector(".node-resolved-tooltip")).toBeNull();
  });
});

// The per-pane copy button, mounted through the real `renderApp` — `mountApp`
// above hand-rolls the layout and never calls `renderPane`, so it cannot see
// the button at all. What is asserted here is the *wiring* (which pane hands
// over which string, and how the outcome is reported); the text each serializer
// produces is pinned by the pure tests in treeView.test.ts and main.test.ts.
describe("pane copy button", () => {
  let writeText: ReturnType<typeof vi.fn>;

  const panelFor = (root: HTMLElement, id: string): HTMLElement =>
    root.querySelector<HTMLElement>(`.panel[data-pane-id="${id}"]`)!;

  const flush = (): Promise<void> => new Promise((resolve) => setTimeout(resolve, 0));

  const mount = (): HTMLElement => {
    const root = document.createElement("div");
    document.body.appendChild(root);
    renderApp(root, new Store(listMin));
    return root;
  };

  beforeAll(stubLayout);

  beforeEach(() => {
    // jsdom implements no clipboard at all, so it is installed per test.
    writeText = vi.fn().mockResolvedValue(undefined);
    Object.defineProperty(navigator, "clipboard", { value: { writeText }, configurable: true });
  });

  afterEach(() => {
    Reflect.deleteProperty(navigator, "clipboard");
  });

  it("gives every pane a copy button", () => {
    const root = mount();
    // Source, plus one per pipeline pane — the operator pane included: the copy
    // affordance belongs to a pane, not to a node shape.
    expect(root.querySelectorAll(".pane-copy").length).toBe(1 + listMin.panes.length);
  });

  it("copies the source text verbatim from the source pane", () => {
    const root = mount();
    root.querySelector<HTMLButtonElement>(".panel.source .pane-copy")!.click();

    // Byte-for-byte, trailing newline included — the editor's own document is
    // not the source of truth here (CodeMirror normalizes line breaks).
    expect(writeText).toHaveBeenCalledWith(listMin.source.text);
  });

  it("copies the serialized tree from a tree pane", () => {
    const root = mount();
    const pane = treePanes[1];
    // By pane id, not by position among `.panel.tree`: the operator pane wears
    // the same panel class, so an index would not say which pane was clicked.
    panelFor(root, pane.id).querySelector<HTMLButtonElement>(".pane-copy")!.click();
    expect(writeText).toHaveBeenCalledWith(
      serializeTree(pane.root, new Map(pane.nodes.map((n) => [n.nodeId, n]))),
    );
  });

  it("copies the serialized graph from the operator pane", () => {
    const root = mount();
    const pane = operatorPaneById(listMin, "post-conversion");

    panelFor(root, pane.id).querySelector<HTMLButtonElement>(".pane-copy")!.click();

    const text = serializeOperatorGraph(pane);
    expect(writeText).toHaveBeenCalledWith(text);
    // Each operator has a row; shared inputs also have reference rows.
    const rows = text.split("\n").filter((line) => !line.includes(": → "));
    expect(rows.length).toBe(pane.nodes.length);
    expect(text).toMatch(/\n {4}\S/);
    expect(text).toContain("Sink(std::io::stdout::_stdout)");
  });

  it("reports a successful copy on the button", async () => {
    const root = mount();
    const button = root.querySelector<HTMLButtonElement>(".panel.source .pane-copy")!;

    button.click();
    await flush();

    expect(button.dataset.state).toBe("copied");
    expect(button.textContent).toBe("Copied");
  });

  it("reports a refused copy rather than looking like it worked", async () => {
    writeText.mockRejectedValue(new DOMException("Denied", "NotAllowedError"));
    const root = mount();
    const button = root.querySelector<HTMLButtonElement>(".panel.source .pane-copy")!;

    button.click();
    await flush();

    expect(button.dataset.state).toBe("failed");
    expect(button.textContent).toBe("Copy failed");
  });

  it("reports failure when the clipboard API is absent", async () => {
    // The non-secure-origin case: a port-forwarded http://<lan-ip>:<port>.
    Reflect.deleteProperty(navigator, "clipboard");
    const root = mount();
    const button = root.querySelector<HTMLButtonElement>(".panel.source .pane-copy")!;

    button.click();
    await flush();

    expect(button.dataset.state).toBe("failed");
  });
});
