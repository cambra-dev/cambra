// How a split's panes share its length: what a drag moves, when it closes a
// pane, and what reopening that pane gives back.

import { describe, expect, it } from "vitest";

import { CLOSE_BELOW, PaneSizes, loadPaneSizes, paneSizesKey } from "./paneSizes";

const both = { before: true, after: true };
const weights = (sizes: PaneSizes) => sizes.ids.map((id) => sizes.weight(id));

describe("a drag", () => {
  it("moves length between the two panes beside the divider, and no other", () => {
    const sizes = new PaneSizes(["a", "b", "c"]);
    const drag = sizes.begin("a", "b", 100, 100, both);
    expect(drag.moveTo(30)).toEqual({ beforePx: 130, afterPx: 70, closing: null });
    expect(weights(sizes)).toEqual([1.3, 0.7, 1]);
    // Measured from where the drag began, not from the last move.
    drag.moveTo(-20);
    expect(weights(sizes)).toEqual([0.8, 1.2, 1]);
    expect(drag.end()).toBeNull();
  });

  it(`marks a pane under ${CLOSE_BELOW}px as closing, until it is dragged back`, () => {
    const sizes = new PaneSizes(["a", "b"]);
    const drag = sizes.begin("a", "b", 100, 100, both);
    expect(drag.moveTo(100 - CLOSE_BELOW).closing).toBeNull();
    expect(drag.moveTo(100 - CLOSE_BELOW + 5).closing).toBe("b");
    expect(drag.moveTo(-90).closing).toBe("a");
    expect(drag.moveTo(-50).closing).toBeNull();
    expect(drag.end()).toBeNull();
  });

  it(`stops a pane that may not close at ${CLOSE_BELOW}px`, () => {
    const sizes = new PaneSizes(["a", "b"]);
    const drag = sizes.begin("a", "b", 100, 100, { before: false, after: true });
    expect(drag.moveTo(-500)).toEqual({
      beforePx: CLOSE_BELOW,
      afterPx: 200 - CLOSE_BELOW,
      closing: null,
    });
    expect(drag.end()).toBeNull();
  });

  it("changes nothing where the pair has no length to divide", () => {
    const sizes = new PaneSizes(["a", "b"]);
    sizes.begin("a", "b", 0, 0, both).moveTo(40);
    expect(weights(sizes)).toEqual([1, 1]);
  });
});

describe("a pane a drag closed", () => {
  /** `a` closed by a drag, its weight lent to `b`. */
  function closed(): PaneSizes {
    const sizes = new PaneSizes(["a", "b", "c"], { weights: { a: 1.5, b: 0.5 }, loans: {} });
    const drag = sizes.begin("a", "b", 150, 50, both);
    drag.moveTo(-140);
    expect(drag.end()).toBe("a");
    return sizes;
  }

  it("keeps the weight it had before the drag, and its neighbour takes the pair's", () => {
    expect(weights(closed())).toEqual([1.5, 2, 1]);
  });

  it("comes back at that weight, which its neighbour returns", () => {
    const sizes = closed();
    sizes.reopened("a");
    expect(weights(sizes)).toEqual([1.5, 0.5, 1]);
    // Returned once.
    sizes.reopened("a");
    expect(weights(sizes)).toEqual([1.5, 0.5, 1]);
  });

  it("leaves a neighbour that has since shrunk below the loan what it has", () => {
    const sizes = closed();
    sizes.begin("b", "c", 200, 100, both).moveTo(-180);
    const b = sizes.weight("b");
    expect(b).toBeLessThan(1.5);
    sizes.reopened("a");
    expect(sizes.weight("b")).toBe(b);
  });

  it("survives a reload, loan included", () => {
    const sizes = new PaneSizes(["a", "b", "c"], closed().stored());
    sizes.reopened("a");
    expect(weights(sizes)).toEqual([1.5, 0.5, 1]);
  });
});

describe("stored sizes", () => {
  it("drops what names no pane or is no weight", () => {
    const sizes = new PaneSizes(["a", "b"], {
      weights: { a: 2, b: -1, gone: 3 },
      loans: { a: { to: "gone", weight: 1 }, b: null as never },
    });
    expect(weights(sizes)).toEqual([2, 1]);
    expect(sizes.stored()).toEqual({ weights: { a: 2 }, loans: {} });
  });

  it("reads anything unparseable as the defaults", () => {
    const key = paneSizesKey("row");
    for (const raw of ["not json", "null", "[1]", '{"weights": 3}']) {
      const stored = loadPaneSizes({ getItem: () => raw }, key);
      expect(weights(new PaneSizes(["a"], stored))).toEqual([1]);
    }
  });

  it("resets the two panes beside a divider to the default", () => {
    const sizes = new PaneSizes(["a", "b", "c"], { weights: { a: 3, b: 0.2, c: 2 }, loans: {} });
    sizes.reset("a", "b");
    expect(weights(sizes)).toEqual([1, 1, 2]);
  });
});
