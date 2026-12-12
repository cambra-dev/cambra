// `stack-map`: the components of a conventional stack beside the one Cambra
// program that replaces them. The fallback is a code block (the program) and a
// table `Component | Lines | In Cambra`, one row per component, where Lines
// is like `3-6` or `3-6, 12`. Selecting a component lights its lines and shows
// its "In Cambra" text; pointing at a line lights the components that own it.
//
// When the code block is a program block (`python run`, `python serve`), the
// figure shows its text as written, because the table's line numbers refer to
// that text. The block stays in the page, hidden and marked `data-static`, with
// the blocks attached to it, so the program keeps its controls and its session
// console below the figure. It runs as written; the figure has no editor.

import { h } from "../dom";
import { highlightLines } from "../highlight";
import { WidgetShapeError } from "./shape";

export interface StackRow {
  component: string;
  lines: [number, number][];
  /** The "In Cambra" cell's content. */
  note: Node[];
}

/** `3-6, 12` -> [[3, 6], [12, 12]]. Accepts an en dash for the hyphen. */
export function parseLineRanges(text: string): [number, number][] | null {
  const ranges: [number, number][] = [];
  for (const part of text.split(",")) {
    const m = /^\s*(\d+)\s*(?:[-–]\s*(\d+)\s*)?$/.exec(part);
    if (!m) return null;
    const from = Number(m[1]);
    const to = m[2] === undefined ? from : Number(m[2]);
    if (from < 1 || to < from) return null;
    ranges.push([from, to]);
  }
  return ranges;
}

const HEADER = ["component", "lines", "in cambra"];

export interface StackMapData {
  code: string;
  rows: StackRow[];
  /** The program block the code comes from, when it is one. */
  block: HTMLElement | null;
}

export function readStackMap(root: HTMLElement): StackMapData {
  // A block attached to a program (an output, a session) is not the program.
  const pre = [...root.querySelectorAll("pre")].find((p) => !p.matches("[data-part-of]"));
  const code = pre && (pre.querySelector("code") ?? pre);
  const table = root.querySelector("table");
  if (code === undefined || table === null) {
    throw new WidgetShapeError("the fallback needs a code block and a table");
  }
  const header = [...table.querySelectorAll("thead th")].map((th) =>
    (th.textContent ?? "").trim().toLowerCase(),
  );
  if (header.join("|") !== HEADER.join("|")) {
    throw new WidgetShapeError("the table's columns must be Component | Lines | In Cambra");
  }
  const text = (code.textContent ?? "").replace(/\n$/, "");
  const lineCount = text.split("\n").length;
  const rows = [...table.querySelectorAll("tbody tr")].map((tr): StackRow => {
    const [component, lines, note] = [...tr.querySelectorAll("td")];
    const ranges = parseLineRanges(lines?.textContent ?? "");
    if (component === undefined || note === undefined || ranges === null) {
      throw new WidgetShapeError(`cannot read the row ${JSON.stringify(tr.textContent)}`);
    }
    if (ranges.some(([, to]) => to > lineCount)) {
      throw new WidgetShapeError(`${component.textContent}: the program has ${lineCount} lines`);
    }
    return {
      component: (component.textContent ?? "").trim(),
      lines: ranges,
      note: [...note.childNodes].map((n) => n.cloneNode(true)),
    };
  });
  if (rows.length === 0) throw new WidgetShapeError("the table has no rows");
  const block = code.closest<HTMLElement>("[data-block]");
  return { code: text, rows, block: block !== null && root.contains(block) ? block : null };
}

const formatRanges = (ranges: [number, number][]) =>
  ranges.map(([a, b]) => (a === b ? `${a}` : `${a}–${b}`)).join(", ");

let instances = 0;

export function stackMap(root: HTMLElement): void {
  const { code, rows, block } = readStackMap(root);
  const id = `cb-stack-map-${++instances}`;
  const owns = (row: number, line: number) =>
    rows[row].lines.some(([a, b]) => a <= line && line <= b);

  const boxes = rows.map((r, i) =>
    h(
      "button",
      {
        type: "button",
        class: "sm-box",
        "aria-pressed": "false",
        "aria-controls": `${id}-program`,
        "data-row": i,
      },
      r.component,
    ),
  );
  const lines = highlightLines(code).map((el, i) => {
    el.classList.add("sm-line");
    el.dataset.line = String(i + 1);
    el.prepend(h("span", { class: "sm-ln", "aria-hidden": "true" }, String(i + 1)));
    return el;
  });
  const note = h("div", { class: "sm-note", id: `${id}-note`, "aria-live": "polite" });

  let pinned: number | null = null;
  let pointed: number[] = [];
  const render = () => {
    const active = pointed.length > 0 ? pointed : pinned === null ? [] : [pinned];
    boxes.forEach((b, i) => {
      b.classList.toggle("is-active", active.includes(i));
      b.setAttribute("aria-pressed", String(pinned === i));
    });
    lines.forEach((l, i) => l.classList.toggle("is-lit", active.some((r) => owns(r, i + 1))));
    note.replaceChildren(
      ...(active.length === 0
        ? [h("span", { class: "sm-note-hint" }, "Select a component to light the lines that replace it.")]
        : active.map((r) =>
            h(
              "p",
              {},
              h("span", { class: "sm-note-name" }, rows[r].component),
              h("span", { class: "sm-note-lines" }, `lines ${formatRanges(rows[r].lines)}`),
              h("span", { class: "sm-note-text" }, ...rows[r].note.map((n) => n.cloneNode(true))),
            ),
          )),
    );
  };

  boxes.forEach((b, i) => {
    b.addEventListener("click", () => {
      pinned = pinned === i ? null : i;
      render();
    });
    const point = () => {
      pointed = [i];
      render();
    };
    const leave = () => {
      pointed = [];
      render();
    };
    b.addEventListener("mouseenter", point);
    b.addEventListener("mouseleave", leave);
    b.addEventListener("focus", point);
    b.addEventListener("blur", leave);
    b.addEventListener("keydown", (ev) => {
      if (ev.key === "Escape") {
        pinned = null;
        render();
      }
    });
  });
  lines.forEach((l, i) => {
    l.addEventListener("mouseenter", () => {
      pointed = rows.flatMap((_, r) => (owns(r, i + 1) ? [r] : []));
      render();
    });
    l.addEventListener("mouseleave", () => {
      pointed = [];
      render();
    });
  });

  const program = h("pre", { class: "cb-code sm-program", id: `${id}-program` }, h("code", {}));
  // Each line is a block, so a lit line's background spans the width.
  program.firstElementChild!.append(...lines);

  // The program's own blocks, kept for its controls; see the comment at the top.
  const kept: HTMLElement[] = [];
  if (block !== null) {
    block.hidden = true;
    block.dataset.static = "";
    kept.push(block, ...root.querySelectorAll<HTMLElement>("[data-part-of]"));
  }

  root.replaceChildren(
    h(
      "figure",
      { class: "stack-map" },
      h(
        "div",
        { class: "sm-stack" },
        h("p", { class: "sm-caption", id: `${id}-stack` }, "Conventional stack"),
        h(
          "ul",
          { class: "sm-boxes", "aria-labelledby": `${id}-stack` },
          ...boxes.map((b) => h("li", {}, b)),
        ),
        note,
      ),
      h("div", { class: "sm-code" }, h("p", { class: "sm-caption" }, "In Cambra"), program),
    ),
    ...kept,
  );
  render();
}
