// What one drawn box holds, line by line, and the size those lines take.
//
// A box is at most `BOX_WIDTH` wide and as tall as its lines. The first line is
// the operator's family square, its kind in the UI face, and its id. The tiling
// follows, wrapped and never cut. Each constant drawn inside the box takes one
// line of its own, prefixed with the input it fills, and is cut to the box's
// width. Selecting the constant shows its whole type in the detail panel.
//
// The lines are decided here rather than by CSS wrapping, because the layout
// needs each box's height before anything is drawn. The pane draws exactly the
// lines this returns, so the height the layout placed is the height drawn.

import type { DrawNode } from "./model";

/** A box's widest, in px. The header may exceed it: a kind's name is never cut. */
export const BOX_WIDTH = 180;
const MIN_WIDTH = 66;
/** Both borders, and the padding either side of the text: `.graph-node` in `style.css`. */
const PAD_X = 1 + 9 + 9 + 1;
/** A border and the padding, above the first line and below the last. */
const PAD_Y = 1 + 5;
/** Height of the header line, which holds the 12px name. */
const HEAD_LINE = 18;
/** Height of every other line, at 10px. */
export const LINE = 14;
/** The header's space between the name and the id: `.graph-head`'s gap and the id's padding. */
const HEAD_GAP = 6 + 8;
/** The family's square and the gap after it: `.graph-swatch`'s width and `.graph-head`'s gap. */
const SWATCH = 8 + 6;
/** How far a wrapped tiling's continuation lines are indented, in px. */
export const INDENT = 8;
/** The font size of every line after the header, against the 11px a measure is taken at. */
const SMALL = 10 / 11;

/** One constant's line: its id, the role it fills in the box's operator, and its type. */
export interface ChipLine {
  id: number;
  role: string;
  text: string;
}

export interface Box {
  /** The tiling, wrapped: concatenated, the lines are the tiling. */
  tiling: string[];
  chips: ChipLine[];
  width: number;
  height: number;
}

/**
 * The box for `node`.
 *
 * `measure` is a text's width at the box's 11px monospace font. Every line
 * after the header is set at 10px of the same face, so its width is scaled, and
 * so is the id. `measureName` is the operator's name, in the UI face.
 */
export function boxOf(
  node: DrawNode,
  measure: (text: string) => number,
  measureName: (text: string) => number,
): Box {
  const small = (text: string) => measure(text) * SMALL;
  const inner = BOX_WIDTH - PAD_X;
  const tiling = node.tiling === null ? [] : wrapText(node.tiling, inner, INDENT, small);
  const chips = node.chips.map((c) => ({ id: c.id, role: c.role, text: c.text }));
  const header = SWATCH + measureName(node.label) + HEAD_GAP + small(`#${node.id}`);
  const content = Math.max(
    0,
    ...tiling.map((line, i) => small(line) + (i > 0 ? INDENT : 0)),
    ...chips.map((c) => small(chipText(c))),
  );
  return {
    tiling,
    chips,
    width: Math.max(MIN_WIDTH, header + PAD_X, Math.min(BOX_WIDTH, content + PAD_X)),
    height: 2 * PAD_Y + HEAD_LINE + LINE * (tiling.length + chips.length),
  };
}

/** A constant's line as drawn: `fn: (Int -> Int)`. */
export function chipText(chip: ChipLine): string {
  return `${chip.role}: ${chip.text}`;
}

/**
 * `text` in lines no wider than `width`, breaking after a space or an opening
 * bracket.
 *
 * Every line after the first is `indent` narrower, since it is drawn indented.
 * A run with no break inside it that is wider than a line is cut by character.
 * No character is dropped or added, so the lines concatenate to `text`.
 */
export function wrapText(
  text: string,
  width: number,
  indent: number,
  measure: (text: string) => number,
): string[] {
  const tokens = text.match(/[^\s({[]*[\s({[]?/g)!.filter((t) => t !== "");
  const lines: string[] = [];
  let line = "";
  const room = () => width - (lines.length > 0 ? indent : 0);
  for (const token of tokens) {
    if (line !== "" && measure(line + token) > room()) {
      lines.push(line);
      line = "";
    }
    let rest = token;
    // A run longer than a whole line goes in by character, filling each line.
    while (line === "" && measure(rest) > room()) {
      let cut = 1;
      while (cut < rest.length && measure(rest.slice(0, cut + 1)) <= room()) cut++;
      lines.push(rest.slice(0, cut));
      rest = rest.slice(cut);
    }
    line += rest;
  }
  if (line !== "") lines.push(line);
  return lines;
}
