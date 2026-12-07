// A drawn box's lines and size, against a fixed-pitch measure so each width is
// a character count.

import { describe, expect, it } from "vitest";

import { BOX_WIDTH, INDENT, LINE, boxOf, wrapText } from "./box";
import type { DrawNode } from "./model";

/**
 * Six pixels a character, at either font size: the scaling is `boxOf`'s concern.
 * It measures the operator's name too, except where a test passes another.
 */
const mono = (text: string) => text.length * 6;

const LONG = "Σ (σ : [Int@1, Int@2]). σ ⤇ {name: String, age: Int, score: (Int ⇒ Int)}";

function node(over: Partial<DrawNode>): DrawNode {
  return { id: 7, label: "MapResult", tiling: "SF(Int)", role: "operator", chips: [], ...over };
}

describe("wrapText", () => {
  const width = 120;
  const room = (i: number) => width - (i > 0 ? INDENT : 0);
  it.each([LONG, "SF(Int)", "a".repeat(50), "Store(UInt) ⤇ (Int, Int)", "x".repeat(19) + "(y)"])(
    "%s: every line fits, and the lines are the text",
    (text) => {
      const lines = wrapText(text, width, INDENT, mono);
      expect(lines.join("")).toBe(text);
      lines.forEach((line, i) => expect(mono(line)).toBeLessThanOrEqual(room(i)));
      // A line ends after a space or an opening bracket, or is a run with no
      // break in it, cut where the next character would not fit.
      lines.slice(0, -1).forEach((line, i) => {
        const atBreak = /[\s({[]$/.test(line);
        const full = mono(line + lines[i + 1][0]) > room(i);
        expect(atBreak || full).toBe(true);
      });
    },
  );

  it("keeps a text that fits on one line", () => {
    expect(wrapText("SF(Int)", width, INDENT, mono)).toEqual(["SF(Int)"]);
  });
});

describe("boxOf", () => {
  it("wraps a long tiling rather than widening past BOX_WIDTH", () => {
    const box = boxOf(node({ tiling: LONG }), mono, mono);
    // As wide as its widest wrapped line, which may fall short of the cap.
    expect(box.width).toBeLessThanOrEqual(BOX_WIDTH);
    expect(box.tiling.length).toBeGreaterThan(1);
    expect(box.tiling.join("")).toBe(LONG);
  });

  it("is as wide as its text when that is narrower", () => {
    expect(boxOf(node({}), mono, mono).width).toBeLessThan(BOX_WIDTH);
  });

  it("widens past BOX_WIDTH for a header, which is never cut", () => {
    const label = "L".repeat(40);
    expect(boxOf(node({ label }), mono, mono).width).toBeGreaterThan(mono(label));
  });

  it("measures the operator's name in the face the header sets it in", () => {
    const wide = (text: string) => text.length * 9;
    const label = "L".repeat(30);
    expect(boxOf(node({ label }), mono, wide).width).toBeGreaterThan(wide(label));
  });

  it("gives each wrapped line and each constant a line of its own", () => {
    const bare = boxOf(node({ tiling: null }), mono, mono);
    const chips = [
      { id: 8, role: "fn", text: "(Int ⇒ Int)" },
      { id: 9, role: "init", text: "Int" },
    ];
    const box = boxOf(node({ tiling: LONG, chips }), mono, mono);
    expect(box.chips.map((c) => c.id)).toEqual([8, 9]);
    expect(box.height - bare.height).toBe(LINE * (box.tiling.length + chips.length));
  });
});
