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
// lines this returns, at the sizes in `BOX`, so the height the layout placed is
// the height drawn.

import type { DrawNode } from "./model";

/** A box's widest, in px. The header may exceed it: a kind's name is never cut. */
export const BOX_WIDTH = 180;
const MIN_WIDTH = 66;

/**
 * The sizes a box is drawn at, in px, and the weights of its two faces.
 *
 * `boxOf` sizes every box from these, and the drawing uses the same values:
 * `OperatorView` writes each as a custom property (`layoutProperties`), and the
 * `.graph-*` rules in `style.css` draw with those properties.
 */
export const BOX = {
  /** `.graph-node`'s border. */
  border: 1,
  /** The padding either side of the text. */
  padX: 9,
  /** The padding above the first line and below the last. */
  padY: 5,
  /** Height of the header line. */
  headLine: 18,
  /** Height of every other line. */
  line: 14,
  /** The header's gap between the family's square, the name and the id. */
  headGap: 6,
  /** The padding before the id, past the gap. */
  idPad: 8,
  /** The family's square. */
  swatch: 8,
  /** How far a wrapped tiling's continuation lines are indented. */
  indent: 8,
  /** The operator's name, in the UI face. */
  nameSize: 12,
  nameWeight: 600,
  /** Every line after the header, and the id, in the monospace face. */
  lineSize: 10,
  lineWeight: 400,
} as const;

/** Both borders, and the padding either side of the text. */
const PAD_X = 2 * (BOX.border + BOX.padX);
/** A border and the padding, above the first line and below the last. */
const PAD_Y = BOX.border + BOX.padY;
/** The header's space between the name and the id. */
const HEAD_GAP = BOX.headGap + BOX.idPad;
/** The family's square and the gap after it. */
const SWATCH = BOX.swatch + BOX.headGap;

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
 * `measure` is a text's width in the face every line after the header is set
 * in, and the id: monospace at `BOX.lineSize`. `measureName` is the operator's
 * name, in the UI face at `BOX.nameSize`.
 */
export function boxOf(
  node: DrawNode,
  measure: (text: string) => number,
  measureName: (text: string) => number,
): Box {
  const inner = BOX_WIDTH - PAD_X;
  const tiling = node.tiling === null ? [] : wrapText(node.tiling, inner, BOX.indent, measure);
  const chips = node.chips.map((c) => ({ id: c.id, role: c.role, text: c.text }));
  const header = SWATCH + measureName(node.label) + HEAD_GAP + measure(`#${node.id}`);
  const content = Math.max(
    0,
    ...tiling.map((line, i) => measure(line) + (i > 0 ? BOX.indent : 0)),
    ...chips.map((c) => measure(chipText(c))),
  );
  return {
    tiling,
    chips,
    width: Math.max(MIN_WIDTH, header + PAD_X, Math.min(BOX_WIDTH, content + PAD_X)),
    height: 2 * PAD_Y + BOX.headLine + BOX.line * (tiling.length + chips.length),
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
