// @vitest-environment jsdom
//
// Scrolling a pane to what it shows: how far a viewport moves for each
// alignment, and that `scrollWithin` moves the scroller it is given.

import { describe, expect, it } from "vitest";

import { scrollDelta, scrollWithin } from "./dom";

// A viewport from 100 to 300, and a span from 400 to 420 below it.
const VIEW = [100, 300] as const;

describe("scrollDelta", () => {
  it("lines a span's start, end or centre up with the viewport's", () => {
    expect(scrollDelta("start", 400, 420, ...VIEW)).toBe(300);
    expect(scrollDelta("start", 400, 420, ...VIEW, 10)).toBe(290);
    expect(scrollDelta("end", 400, 420, ...VIEW)).toBe(120);
    expect(scrollDelta("center", 400, 420, ...VIEW)).toBe(210);
  });

  it("moves by the least that shows the span, and not at all when it shows", () => {
    expect(scrollDelta("nearest", 400, 420, ...VIEW)).toBe(120);
    expect(scrollDelta("nearest", 40, 60, ...VIEW)).toBe(-60);
    expect(scrollDelta("nearest", 150, 170, ...VIEW)).toBe(0);
    // A margin counts as outside.
    expect(scrollDelta("nearest", 105, 125, ...VIEW, 10)).toBe(-5);
  });
});

describe("scrollWithin", () => {
  it("moves the scroller it is given to its target", () => {
    const page = document.createElement("div");
    const scroller = document.createElement("div");
    const target = document.createElement("div");
    page.appendChild(scroller);
    scroller.appendChild(target);
    // jsdom lays nothing out, so the geometry is stated.
    scroller.getBoundingClientRect = () => new DOMRect(0, VIEW[0], 300, VIEW[1] - VIEW[0]);
    Object.defineProperty(scroller, "clientHeight", { value: VIEW[1] - VIEW[0] });
    Object.defineProperty(scroller, "clientWidth", { value: 300 });
    target.getBoundingClientRect = () => new DOMRect(500, 400, 40, 20);

    scrollWithin(scroller, target, "start", "center");
    expect(scroller.scrollTop).toBe(300);
    expect(scroller.scrollLeft).toBe(520 - 150);
    expect(page.scrollTop).toBe(0);
  });
});
